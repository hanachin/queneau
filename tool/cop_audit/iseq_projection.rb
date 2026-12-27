# frozen_string_literal: true

module CopAudit
  # Diagnostic comparison only. Label names depend on instruction widths.
  module ISeqProjection
    HEADER = 'YARVInstructionSequence/SimpleDataFormat'

    private

    def project(value, labels)
      case value
      when Array
        labels = frame(value) if value.first == HEADER
        value.map { |item| project(item, labels) }
      when Hash then value.transform_values { |item| project(item, labels) }
      when Symbol then labels.fetch(value, value)
      else value
      end
    end

    def frame(iseq)
      iseq[4] = iseq[4].except(:node_id, :node_ids, :code_location, :source_hash)
      labels = iseq[13].grep(Symbol).grep(/\Alabel_\d+\z/)
      labels.each_with_index.to_h { |name, i| [name, :"label_#{i}"] }
    end
  end
end
