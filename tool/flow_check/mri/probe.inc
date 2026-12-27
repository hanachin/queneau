/* Test-only, single-threaded miniruby. Snapshot fields before each body or
 * literal is written. Only pointer-to-index translation needs the completed
 * tables. No serialized bytes, offsets or iseq#to_a are read here. */
struct q_token { char kind; uint64_t value; };
static struct q_token *q_tokens;
static size_t q_len, q_cap;
static FILE *q_file;

static void
q_push(char kind, uint64_t value)
{
    if (q_len == q_cap) {
        q_cap = q_cap ? q_cap * 2 : 4096;
        REALLOC_N(q_tokens, struct q_token, q_cap);
    }
    q_tokens[q_len++] = (struct q_token){kind, value};
}

static void q_line(char c) { q_push(c, 0); }
static void q_num(uint64_t n) { q_push('n', n); }
static void q_obj(VALUE v) { q_push('o', v); }
static void q_child(const rb_iseq_t *s) { q_push('s', (uintptr_t)s); }

static void
q_id(ID id, int bias)
{
    if (id && rb_id2name(id)) q_push(bias ? 'm' : 'o', rb_id2sym(id));
    else q_num(bias);
}

static void
q_bytes(const void *ptr, size_t size)
{
    const unsigned char *p = ptr;
    for (size_t i = 0; i < size; i++) q_num(p[i]);
}

static void
q_begin(const rb_iseq_t *iseq)
{
    const char *path = getenv("QUENEAU_SNAPSHOT");
    if (!path) return;
    if (q_file || !(q_file = fopen(path, "wx"))) rb_raise(rb_eRuntimeError, "snapshot open");
    q_line('S');
    q_num(ISEQ_BODY(iseq)->source_hash);
}

static void
q_finish(struct ibf_dump *dump)
{
    if (!q_file) return;
    for (size_t i = 0; i < q_len; i++) {
        char kind = q_tokens[i].kind;
        uint64_t val = q_tokens[i].value;
        if (kind == 'o' || kind == 'm' || kind == 's') {
            st_table *table = kind == 's' ? dump->iseq_table : dump->global_buffer.obj_table;
            int slot = ibf_table_lookup(table, val);
            if (slot < 0 && !(kind == 's' && !val))
                rb_raise(rb_eRuntimeError, "unresolved snapshot reference");
            val = slot + (kind != 'o');
        }
        else if (kind != 'n') {
            if (i) fputc('\n', q_file);
            fputc(kind, q_file);
            continue;
        }
        fprintf(q_file, " %"PRIu64, val);
    }
    fputc('\n', q_file);
    if (ferror(q_file) || fclose(q_file)) rb_raise(rb_eRuntimeError, "snapshot write");
    q_file = NULL;
    q_len = 0;
}

/* Independent projection of the flow subset, including unreachable sites.
 * Use MRI's instruction widths and direct call-data pointers. */
static bool
q_flow_op(VALUE op)
{
    switch (op) {
      case BIN(leave): case BIN(jump): case BIN(branchif): case BIN(branchunless): case BIN(branchnil):
      case BIN(putself): case BIN(putnil): case BIN(putobject): case BIN(putobject_INT2FIX_0_):
      case BIN(putobject_INT2FIX_1_): case BIN(getlocal): case BIN(getlocal_WC_0): case BIN(getlocal_WC_1):
      case BIN(setlocal): case BIN(setlocal_WC_0): case BIN(setlocal_WC_1): case BIN(getinstancevariable):
      case BIN(getglobal): case BIN(getspecial): case BIN(opt_getconstant_path): case BIN(pop):
      case BIN(dup): case BIN(swap): case BIN(topn): case BIN(newarray): case BIN(newrange):
      case BIN(objtostring): case BIN(anytostring): case BIN(concatstrings): case BIN(dupstring):
      case BIN(dupchilledstring): case BIN(checkmatch): case BIN(opt_send_without_block): case BIN(opt_eq):
      case BIN(opt_aref): case BIN(opt_length): case BIN(opt_plus): case BIN(opt_and): case BIN(opt_minus):
      case BIN(opt_mult): case BIN(opt_mod): case BIN(opt_le): case BIN(opt_lt): case BIN(opt_gt):
      case BIN(opt_ge): case BIN(opt_empty_p): case BIN(opt_or): case BIN(opt_nil_p): case BIN(opt_not):
      case BIN(opt_size): case BIN(opt_ltlt): case BIN(opt_regexpmatch2): case BIN(opt_reverse):
      case BIN(opt_newarray_send): case BIN(opt_succ): case BIN(adjuststack): case BIN(duphash):
      case BIN(duparray): case BIN(newhash):
        return true;
      default:
        return false;
    }
}

static void
q_flow(const rb_iseq_t *iseq, const VALUE *code)
{
    const struct rb_iseq_constant_body *b = ISEQ_BODY(iseq);
    if (b->param.opt_num || (b->catch_table && b->catch_table->size)) return;
    unsigned int calls = 0;
    for (unsigned int pc = 0; pc < b->iseq_size; pc += insn_len(code[pc])) {
        if (!q_flow_op(code[pc])) return;
        if (insn_op_types(code[pc])[0] == TS_CALLDATA) calls++;
    }
    if (calls != b->ci_size) return;
    q_line('F');
    for (unsigned int pc = 0; pc < b->iseq_size;) {
        VALUE op = code[pc];
        unsigned int next = pc + insn_len(op);
        q_line('G'); q_num(pc); q_num(op);
        q_num(rb_iseq_insn_info_at(iseq, pc).events & ~RUBY_EVENT_LINE);
        switch (op) {
          case BIN(leave): q_num(0); break;
          case BIN(jump): case BIN(branchif): case BIN(branchunless): case BIN(branchnil):
            q_num(op == BIN(jump) ? 1 : 2);
            q_num((OFFSET)next + (OFFSET)code[pc+1]);
            if (op != BIN(jump)) q_num(next);
            break;
          default: q_num(1); q_num(next);
        }
        const char *kinds = insn_op_types(op);
        for (unsigned int i = 0; kinds[i]; i++) {
            VALUE v = code[pc+1+i];
            switch (kinds[i]) {
              case TS_OFFSET: break;
              case TS_VALUE: q_obj(v); break;
              case TS_ID: q_id(v, 0); break;
              case TS_IC: case TS_IVC:
                q_num(ISEQ_IS_ENTRY_INDEX(b, kinds[i], (const void *)v)); break;
              case TS_CALLDATA: {
                const struct rb_callinfo *ci = ((const struct rb_call_data *)v)->ci;
                if (!ci) rb_raise(rb_eRuntimeError, "empty call site");
                q_id(vm_ci_mid(ci), 1); q_num(vm_ci_flag(ci)); q_num(vm_ci_argc(ci));
                const struct rb_callinfo_kwarg *args = vm_ci_kwarg(ci);
                q_num(args ? args->keyword_len : 0);
                if (args) for (int j = 0; j < args->keyword_len; j++) q_obj(args->keywords[j]);
                break;
              }
              default: q_num(v);
            }
        }
        pc = next;
    }
}

static void
q_body(const rb_iseq_t *iseq)
{
    if (!q_file) return;
    const struct rb_iseq_constant_body *b = ISEQ_BODY(iseq);
    q_line('B');
    q_num(b->iseq_size); q_num(b->ci_size); q_num(b->type);
    /* Report the individual flags as stored in memory. */
#define Q_FLAG(name) q_num(b->param.flags.name)
    Q_FLAG(has_lead); Q_FLAG(has_opt); Q_FLAG(has_rest); Q_FLAG(has_post);
    Q_FLAG(has_kw); Q_FLAG(has_kwrest); Q_FLAG(has_block); Q_FLAG(ambiguous_param0);
    Q_FLAG(accepts_no_kwarg); Q_FLAG(ruby2_keywords); Q_FLAG(anon_rest); Q_FLAG(anon_kwrest);
    Q_FLAG(use_block); Q_FLAG(forwardable); Q_FLAG(accepts_no_block);
#undef Q_FLAG
    q_num(b->param.size); q_num(b->param.lead_num); q_num(b->param.opt_num);
    q_num(b->param.post_num); q_num(b->param.block_start);
    q_obj(b->location.pathobj); q_num(b->no_realpath);
    VALUE label = b->location.label;
    if (b->type == ISEQ_TYPE_METHOD) {
        VALUE sym = rb_check_symbol(&label);
        if (!NIL_P(sym) && rb_sym2str(sym) == label) label = sym;
    }
    q_obj(label);
    q_num(b->catch_table ? b->catch_table->size : 0);
    q_child(b->parent_iseq); q_child(b->local_iseq); q_child(ISEQ_MANDATORY_ONLY_ISEQ(iseq));
    q_num(ISEQ_FLIP_CNT(iseq)); q_num(b->local_table_size);
    q_num(b->ivc_size); q_num(b->icvarc_size); q_num(b->ic_size);
    q_num(b->stack_max); q_num(b->builtin_attrs); q_num(b->prism);
    q_line('P');
    q_num(b->location.first_lineno); q_num(b->location.node_id);
    q_num(b->location.code_location.beg_pos.lineno); q_num(b->location.code_location.beg_pos.column);
    q_num(b->location.code_location.end_pos.lineno); q_num(b->location.code_location.end_pos.column);

    const VALUE *code = rb_iseq_original_iseq(iseq);
    for (unsigned int pc = 0; pc < b->iseq_size;) {
        struct iseq_insn_info_entry info = rb_iseq_insn_info_at(iseq, pc);
        VALUE op = code[pc];
        q_line('I'); q_num(pc); q_num(op); q_num(info.events); q_num(info.line_no);
        pc++;
        for (const char *kind = insn_op_types(op); *kind; kind++) {
            VALUE v = code[pc++];
            switch (*kind) {
              case TS_VALUE: case TS_CDHASH: q_obj(v); break;
              case TS_ISEQ: q_child((const rb_iseq_t *)v); break;
              case TS_ID: q_id(v, 0); break;
              case TS_IC: case TS_IVC: case TS_ICVARC:
                q_num(ISEQ_IS_ENTRY_INDEX(b, *kind, (const void *)v)); break;
              case TS_CALLDATA: q_num((const struct rb_call_data *)v - b->call_data); break;
              default: q_num(v);
            }
        }
    }
    q_flow(iseq, code);
    q_line('O');
    if (b->param.opt_num) q_bytes(b->param.opt_table, sizeof(VALUE)*(b->param.opt_num+1));
    q_line('K');
    const struct rb_iseq_param_keyword *kw = b->param.keyword;
    if (kw) {
        q_bytes(kw, 16);
        for (int i = 0; i < kw->num; i++) q_id(kw->table[i], 0);
        for (int i = 0; i < kw->num - kw->required_num; i++) q_obj(kw->default_values[i]);
    }
    unsigned int size;
    const uint8_t *ids = rb_iseq_node_ids(b, &size);
    q_line('D'); q_bytes(ids, size);
    q_line('L');
    for (unsigned int i = 0; i < b->local_table_size; i++) {
        ID id = b->local_table[i];
        if (!id || !rb_id2name(id)) q_obj(ULONG2NUM(id));
        else q_id(id, 0);
    }
    q_line('V');
    if (iseq_has_lvar_states_p(b)) q_bytes(iseq_lvar_states(b), ISEQ_LVAR_STATES_BUFLEN(b->local_table_size));
    q_line('H');
    if (b->catch_table) {
        for (unsigned int i = 0; i < b->catch_table->size; i++) {
            const struct iseq_catch_table_entry e = b->catch_table->entries[i];
            q_child(e.iseq); q_num(e.type); q_num(e.start); q_num(e.end); q_num(e.cont); q_num(e.sp);
        }
    }
    for (unsigned int i = 0; i < b->ci_size; i++) {
        q_line('C');
        const struct rb_callinfo *ci = b->call_data[i].ci;
        if (!ci) { q_num(0); continue; }
        q_id(vm_ci_mid(ci), 1); q_num(vm_ci_flag(ci)); q_num(vm_ci_argc(ci));
        const struct rb_callinfo_kwarg *keys = vm_ci_kwarg(ci);
        q_num(keys ? keys->keyword_len : 0);
        if (keys) for (int j = 0; j < keys->keyword_len; j++) q_obj(keys->keywords[j]);
    }
    q_line('U');
    if (b->outer_variables) {
        size_t n = rb_id_table_size(b->outer_variables);
        struct outer_variable_list *list = xmalloc(offsetof(struct outer_variable_list, pairs) +
                                                   n * sizeof(struct outer_variable_pair));
        list->num = 0;
        rb_id_table_foreach(b->outer_variables, store_outer_variable, list);
        ruby_qsort(list->pairs, n, sizeof(struct outer_variable_pair), outer_variable_cmp, NULL);
        for (size_t i = 0; i < n; i++) {
            q_id(list->pairs[i].id, 0); q_num(list->pairs[i].val);
        }
        xfree(list);
    }
    q_line('A');
    for (unsigned int i = 0; i < b->ic_size; i++) {
        rb_const_path_t path = ISEQ_IS_IC_ENTRIES(b)[i].const_path;
        q_num(const_path_size(path)); q_num(const_path_absolute_p(path));
        for (size_t j = 0; j < const_path_size(path); j++) q_id(const_path_aref(path, j), 0);
    }
}

static int
q_entry(st_data_t key, st_data_t value, st_data_t raw)
{
    q_obj(key);
    if (raw) q_num(value);
    else q_obj(value);
    return ST_CONTINUE;
}

static void
q_literal(VALUE obj)
{
    if (!q_file) return;
    bool direct = SPECIAL_CONST_P(obj) && !SYMBOL_P(obj) && !RB_FLOAT_TYPE_P(obj);
    q_line('T');
    q_num(TYPE(obj)); q_num(direct); q_num(!!OBJ_FROZEN(obj));
    q_num(direct || (!SPECIAL_CONST_P(obj) && !RBASIC_CLASS(obj)));
    if (direct) { q_num(obj); return; }
    switch (TYPE(obj)) {
      case T_CLASS: {
        VALUE classes[] = { rb_cObject, rb_cArray, rb_eStandardError, rb_eNoMatchingPatternError,
                            rb_eTypeError, rb_eNoMatchingPatternKeyError };
        for (size_t i = 0; i < numberof(classes); i++) {
            if (obj == classes[i]) { q_num(i); return; }
        }
        rb_raise(rb_eRuntimeError, "unknown class");
      }
      case T_FLOAT: {
        double d = RFLOAT_VALUE(obj);
        q_bytes(&d, sizeof(d)); break;
      }
      case T_STRING: case T_SYMBOL: {
        VALUE str = SYMBOL_P(obj) ? rb_sym2str(obj) : obj;
        int idx = rb_enc_get_index(str);
        if (idx > RUBY_ENCINDEX_BUILTIN_MAX) {
            const char *name = rb_enc_name(rb_enc_from_index(idx));
            q_num(0); q_num(strlen(name)); q_bytes(name, strlen(name));
        }
        else { q_num(1); q_num(idx); }
        q_num(rb_enc_str_coderange(str) / ENC_CODERANGE_7BIT);
        q_bytes(RSTRING_PTR(str), RSTRING_LEN(str)); break;
      }
      case T_REGEXP:
        q_num((uint8_t)rb_reg_options(obj)); q_obj(RREGEXP_SRC(obj)); break;
      case T_ARRAY:
        for (long i = 0; i < RARRAY_LEN(obj); i++) q_obj(RARRAY_AREF(obj, i));
        break;
      case T_HASH: rb_hash_foreach(obj, q_entry, 0); break;
      case T_STRUCT: {
        VALUE first, last;
        int exclude;
        if (!rb_range_values(obj, &first, &last, &exclude)) rb_raise(rb_eRuntimeError, "unknown struct");
        q_obj(first); q_obj(last); q_num(exclude); break;
      }
      case T_BIGNUM: {
        ssize_t len = BIGNUM_LEN(obj);
        q_num(BIGNUM_SIGN(obj) ? len : -len);
        q_bytes(BIGNUM_DIGITS(obj), len * sizeof(BDIGIT)); break;
      }
      case T_DATA: {
        const char *name = rb_enc_name(rb_to_encoding(obj));
        q_num(IBF_OBJECT_DATA_ENCODING); q_bytes(name, strlen(name)+1); break;
      }
      case T_COMPLEX: case T_RATIONAL:
        q_obj(RCOMPLEX(obj)->real); q_obj(RCOMPLEX(obj)->imag); break;
      case T_IMEMO:
        q_num(imemo_type(obj));
        if (imemo_type(obj) == imemo_cdhash) st_foreach(rb_imemo_cdhash_tbl(obj), q_entry, 1);
        break;
      default: rb_raise(rb_eRuntimeError, "unknown literal");
    }
}
