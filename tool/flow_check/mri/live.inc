/* Development builds only. Only the fixture driver enables this, and
 * only its synthetic methods have this path. Never print object addresses. */
/* Additional handler/leave probes are opt-in, including in this build. */
static const char *q_unwind;
static const char *q_point;
static bool q_nested;
static bool q_repeat;
static bool q_calls;
static bool q_poll_inputs;
static bool q_include_jumps;
static bool q_jump;
static const VALUE *q_branch_base;
static int q_skip;

static bool
q_fixture(const rb_control_frame_t *cfp)
{
    static int enabled = -1;
    if (enabled < 0) {
        enabled = getenv("QUENEAU_TEST_VM") != NULL;
        q_unwind = getenv("QUENEAU_TEST_UNWIND");
        q_nested = q_unwind && getenv("QUENEAU_TEST_NESTED");
        q_repeat = q_nested && getenv("QUENEAU_TEST_REPEAT");
        q_calls = q_unwind && getenv("QUENEAU_TEST_CALLS");
        q_poll_inputs = getenv("QUENEAU_TEST_POLL_INPUTS") != NULL;
        q_include_jumps = getenv("QUENEAU_TEST_JUMPS") != NULL;
    }
    if (!enabled || !cfp || !VM_FRAME_RUBYFRAME_P(cfp)) return false;
    const rb_iseq_t *iseq = CFP_ISEQ(cfp);
    if (!iseq) return false;
    int type = ISEQ_BODY(iseq)->type;
    if (type != ISEQ_TYPE_METHOD && !(q_nested && type == ISEQ_TYPE_BLOCK) &&
        !(q_unwind && (type == ISEQ_TYPE_RESCUE || type == ISEQ_TYPE_ENSURE))) return false;
    VALUE path = rb_iseq_path(iseq);
    static const char fixture[] = "<queneau-vm-test>";
    return RB_TYPE_P(path, T_STRING) && RSTRING_LEN(path) == sizeof(fixture)-1 &&
        memcmp(RSTRING_PTR(path), fixture, sizeof(fixture)-1) == 0;
}

static void
q_value(VALUE v)
{
    if (v == Qnil) fputs(" n", stderr);
    else if (v == Qtrue) fputs(" t", stderr);
    else if (v == Qfalse) fputs(" f", stderr);
    else if (FIXNUM_P(v)) fprintf(stderr, " %ld", FIX2LONG(v));
    else fputs(" object", stderr);
}

/* Single-threaded, non-reentrant fixtures only. The exceptions are
 * synthetic, not OS signals. Disarm before raising (unwind can poll). */
static bool q_branch;
static int q_count;
static bool q_mark_branches;
static int q_inject = -1;
static bool q_fired;

/* An optional argument can select a non-zero first PC. Conversely
 * a backward branch can revisit PC zero in the same invocation. */
static void
q_method_pushed(const rb_control_frame_t *cfp)
{
    if (!q_fixture(cfp)) return;
    q_count = 0;
    q_fired = false;
    q_skip = q_nested && getenv("QUENEAU_TEST_SECOND");
}

static void
q_unwind_pop(const rb_control_frame_t *cfp)
{
    if (!q_fixture(cfp) || !q_unwind) return;
    int type = ISEQ_BODY(CFP_ISEQ(cfp))->type;
    q_point = type == ISEQ_TYPE_RESCUE ? "rescue-pop" :
        type == ISEQ_TYPE_ENSURE ? "ensure-pop" :
        type == ISEQ_TYPE_BLOCK ? "block-pop" : "method-pop";
    q_branch = false;
}

static void
q_poll(const rb_control_frame_t *cfp)
{
    /* Observe the live SP at CHECK_INTS, before the branch trailer.
     * q_enter just recorded the base in the same fixture frame. */
    if (q_poll_inputs && q_branch) {
        fputs(q_jump ? "Q j" : "Q", stderr);
        for (const VALUE *p = cfp->sp; p > q_branch_base;) q_value(*--p);
        fputc('\n', stderr);
    }
    fputs(q_mark_branches && q_branch ? "B\n" : "P\n", stderr);
    if (q_point) {
        const char *point = q_point;
        q_point = NULL;
        fprintf(stderr, "K %s\n", point);
        if (!q_fired && !strcmp(q_unwind, point) && q_skip-- == 0) {
            q_fired = true;
            q_branch = false;
            rb_raise(rb_eInterrupt, "injected at %s", point);
        }
    }
    if (!q_branch) return;
    q_branch = false;
    if (q_count < q_inject && ++q_count == q_inject) {
        /* A returning handler can change a captured local while leaving
         * a different value on the suspended stack. The fixed fixture
         * has already created a Binding for this frame. */
        const char *slot = getenv("QUENEAU_TEST_BRANCH_WRITE");
        if (slot && (!strcmp(slot, "x") || !strcmp(slot, "y"))) {
            VALUE scope = rb_ivar_get(cfp->self, rb_intern("@queneau_scope"));
            rb_funcall(scope, rb_intern("local_variable_set"), 2, ID2SYM(rb_intern(slot)), Qnil);
            fprintf(stderr, "W %s\n", slot);
            return;
        }
        rb_raise(rb_eInterrupt, "injected at branch checkpoint");
    }
}

static void
q_enter(const rb_control_frame_t *cfp, const VALUE *pc, const VALUE *base, const char *name)
{
    if (q_inject < 0) {
        const char *at = getenv("QUENEAU_TEST_BRANCH_INTERRUPT");
        q_mark_branches = at != NULL;
        char *end;
        long n = at ? strtol(at, &end, 10) : 0;
        q_inject = n > 0 && n <= INT_MAX && !*end ? (int)n : 0;
    }
    int type = ISEQ_BODY(CFP_ISEQ(cfp))->type;
    if (pc == ISEQ_BODY(CFP_ISEQ(cfp))->iseq_encoded) {
        if (q_unwind && (type == ISEQ_TYPE_RESCUE || type == ISEQ_TYPE_ENSURE)) {
            const rb_control_frame_t *parent = RUBY_VM_PREVIOUS_CONTROL_FRAME(cfp);
            fprintf(stderr, "H %s %ld\n", type == ISEQ_TYPE_RESCUE ? "rescue" : "ensure",
                    (long)(parent->pc - ISEQ_BODY(CFP_ISEQ(parent))->iseq_encoded));
        }
    }
    long offset = (long)(pc - ISEQ_BODY(CFP_ISEQ(cfp))->iseq_encoded);
    if (q_calls && type == ISEQ_TYPE_METHOD) {
        /* Fixed methods with no escaped environment, including calls
         * that skip one or more optional argument initializers. */
        const rb_control_frame_t *parent = RUBY_VM_PREVIOUS_CONTROL_FRAME(cfp);
        if (q_fixture(parent)) {
            fprintf(stderr, "L %ld", (long)(parent->pc - ISEQ_BODY(CFP_ISEQ(parent))->iseq_encoded));
        }
        else fputs("L -", stderr);
        unsigned int size = ISEQ_BODY(CFP_ISEQ(cfp))->local_table_size;
        for (unsigned int j = 0; j < size; j++) q_value(cfp->ep[-3-(int)j]);
        fputc('\n', stderr);
    }
    if (q_repeat && type == ISEQ_TYPE_BLOCK && !strcmp(name, "getlocal_WC_0") &&
        (offset <= 1 || offset == 9)) {
        /* Only the fixed |x, arg| blocks, possibly with one saved local. */
        unsigned int size = ISEQ_BODY(CFP_ISEQ(cfp))->local_table_size;
        if (size == 2 || size == 3) {
            fprintf(stderr, "E entry %ld", offset);
            q_value(cfp->ep[-(int)size - 2]);
            if (size == 3) q_value(cfp->ep[-3]);
            fputc('\n', stderr);
        }
    }
    if (q_unwind) {
        q_point = NULL;
        if (!strcmp(name, "leave")) {
            q_point = type == ISEQ_TYPE_RESCUE ? "rescue-leave" :
                type == ISEQ_TYPE_BLOCK ? "block-leave" : "method-leave";
        }
        else if (type == ISEQ_TYPE_RESCUE && !strcmp(name, "branchunless")) {
            q_point = offset == 6 ? "rescue-miss" : "rescue-skip";
        }
        else if (q_repeat && type == ISEQ_TYPE_BLOCK) {
            if (offset == 5 && !strcmp(name, "branchunless")) q_point = "redo-pass";
            if (offset == 7 && !strcmp(name, "jump")) q_point = "redo-jump";
        }
    }
    /* Forward jumps also execute RUBY_VM_CHECK_INTS. Count them for
     * clients comparing all branch exits, including the implicit join
     * before a rescue/ensure epilogue. */
    q_jump = q_include_jumps && !strcmp(name, "jump");
    bool handler_jump = q_jump && (type == ISEQ_TYPE_RESCUE || type == ISEQ_TYPE_ENSURE) &&
        getenv("QUENEAU_TEST_HANDLER_JUMPS");
    q_branch = !q_point && (type == ISEQ_TYPE_METHOD || type == ISEQ_TYPE_BLOCK || handler_jump) &&
        (q_jump || !strcmp(name, "branchunless") || !strcmp(name, "branchnil") || !strcmp(name, "branchif"));
    if (q_poll_inputs && q_branch) q_branch_base = base;
    fprintf(stderr, "I %ld %s", (long)(pc - ISEQ_BODY(CFP_ISEQ(cfp))->iseq_encoded), name);
    for (const VALUE *p = cfp->sp; p > base;) q_value(*--p);
    fputc('\n', stderr);
}

#undef DEBUG_ENTER_INSN
#define DEBUG_ENTER_INSN(name) do { \
    if (q_fixture(GET_CFP())) q_enter(GET_CFP(), GET_PC(), vm_base_ptr(GET_CFP()), name); \
} while (0)

#undef RUBY_VM_CHECK_INTS
#define RUBY_VM_CHECK_INTS(ec) do { \
    if (q_fixture((ec)->cfp)) q_poll((ec)->cfp); \
    rb_vm_check_ints(ec); \
} while (0)
