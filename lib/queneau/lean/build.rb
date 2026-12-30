# frozen_string_literal: true

require 'digest/sha2'
require 'fileutils'

module Queneau
  module Lean
    # Build from the installed gem in a private directory, never in the
    # target checkout. Publish a complete binary by a same-filesystem rename.
    module Build
      ROOT = File.expand_path('../../../tool/flow_check', __dir__).freeze
      CONTEXTS = %w[Contexts Composition CompositionIBF Branches BranchIBF Handlers HandlerIBF
                    Nested NestedIBF Repeat RepeatIBF].map { |name| "experiments/#{name}.lean".freeze }.freeze
      FILES = (%w[lean-toolchain lakefile.toml lake-manifest.json Flow.lean Indexed.lean
                  Compact.lean IBFReader.lean Literals.lean
                  LiteralIndex.lean IBF.lean IBFWriter.lean Roundtrip.lean Linear.lean
                  Opcodes.lean Images.lean Machine.lean Facts.lean Suspension.lean GuardTrail.lean
                  GuardFlow.lean GuardIBF.lean GuardDetails.lean ClosedGuards.lean Differences.lean
                  CallContracts.lean ScopedCall.lean FormalArguments.lean ScopeProof.lean ScopeWire.lean Evidence.lean
                  StringConversion.lean ReturnLaw.lean
                  SiteProgram.lean SiteCaches.lean SiteGuard.lean
                  SitePredicates.lean SiteEffects.lean SiteAliases.lean SiteMethods.lean
                  SiteFallthrough.lean SiteReads.lean
                  SiteSignatures.lean SiteIdentity.lean SiteGlobals.lean SiteExchange.lean SiteSeries.lean
                  ArrayIndex.lean OffsetPool.lean SiteOffsets.lean
                  SiteCatalog.lean
                  SiteLiteral.lean
                  SiteArrayText.lean SitePieces.lean SitePieceMeaning.lean SiteLaws.lean SiteMeaning.lean
                  BodySimulation.lean BodySegments.lean BodyJoin.lean BodyPredicate.lean
                  BodyAnswers.lean DecisionNil.lean
                  DecisionModel.lean BodyBranches.lean
                  BodyFallthrough.lean BodyIdentity.lean
                  BodyIdentityVM.lean
                  BodyIdentityRuntime.lean
                  BodyGlobals.lean BodyReads.lean DecisionReplay.lean BodyReadChain.lean
                  BodyReadFrame.lean
                  BodyRepeat.lean
                  BodyReadContracts.lean
                  BodyReadVM.lean BodyShortCircuit.lean BodyPlan.lean
                  BodyTerminal.lean
                  BodySteps.lean BodyMachine.lean BodyGuard.lean BodyLaws.lean BodyText.lean BodyCheck.lean
                  BodyIndex.lean
                  BodyBlocks.lean BodyIBF.lean
                  BodyBatch.lean BodyImage.lean BodyCalls.lean BodyStack.lean
                  FrameMove.lean FrameMachine.lean FramePlan.lean FrameCheck.lean FrameParent.lean
                  FrameFile.lean FrameDetails.lean
                  FrameTrace.lean FrameContracts.lean FrameComposition.lean FrameEntry.lean
                  FrameNumbers.lean
                  LocalStates.lean JumpGraph.lean JumpRows.lean JumpHistory.lean
                  TraceAgreement.lean BranchPaths.lean BranchReturn.lean
                  BranchFork.lean BranchChoice.lean
                  DecisionStep.lean DecisionWalk.lean
                  HoistValues.lean HoistInputs.lean
                  OperandContracts.lean HoistModel.lean HoistContract.lean HoistCheck.lean
                  HoistStep.lean HoistPaths.lean HoistProof.lean HoistSearch.lean
                  DecisionJoint.lean DecisionLanding.lean DecisionSite.lean
                  DecisionContracts.lean DecisionSearch.lean
                  BranchPlans.lean BranchRows.lean
                  BranchSimulation.lean BranchDecision.lean BranchEntry.lean
                  JumpSimulation.lean JumpDecision.lean JumpEntry.lean
                  BodyOrigins.lean
                  BodyFrames.lean BodySources.lean BodyLocals.lean BodyParameters.lean BodyReach.lean
                  BodyAssignments.lean BodyTruth.lean BodyInputs.lean BodyArithmetic.lean BodyScope.lean
                  BodyFormals.lean BodyFields.lean BodyCaptured.lean BodyArguments.lean BodyRoutes.lean
                  BodyOperands.lean BodyFactory.lean BodyExceptionSources.lean BodyExceptions.lean
                  BodyExpression.lean BodyStrings.lean BodyStringSources.lean BodyHidden.lean
                  BodyPieceState.lean
                  BodyArrayText.lean BodyPieceOps.lean BodyPieceFrames.lean BodyPieces.lean
                  BodyMoved.lean BodyExchange.lean
                  BodyOffsets.lean BodyOffsetInputs.lean BodyTrailing.lean BodyDuplicate.lean
                  BodyContext.lean BodyFile.lean
                  BodyPacked.lean BodyProviders.lean BodyRelay.lean
                  BodyPathValues.lean BodyLineage.lean BodyBindings.lean
                  FrameShape.lean BodyRequirements.lean BodyRanges.lean
                  BodyConsumers.lean BodyPrepared.lean
                  BodyDelivery.lean BodyRangeInputs.lean BodyFallback.lean BodyMethods.lean BodyAliases.lean
                  BodyProtocols.lean BodyReadRuntime.lean CallOmission.lean
                  BodyDispatch.lean BodyStandard.lean BodyDependencies.lean
                  BodyDestructure.lean BodyDestructureVM.lean BodySelected.lean BodyInitial.lean
                  BodyCompatibility.lean BodyProjection.lean
                  NumberScope.lean NumberStores.lean NumberEvidence.lean NumberAdmission.lean
                  Composed.lean ScopedPolls.lean FileNumberProof.lean SiteDetails.lean ContractDetails.lean
                  YieldLaw.lean YieldGuards.lean BlockGuards.lean Wire.lean Main.lean] + CONTEXTS).freeze

      module_function

      def binary
        cache = ENV.fetch('XDG_CACHE_HOME', nil)
        cache = File.join(Dir.home, '.cache') unless cache&.start_with?('/')
        dir = File.join(cache, 'queneau', RUBY_PLATFORM, fingerprint)
        path = File.join(dir, 'flow-check')
        return path if File.executable?(path)

        FileUtils.mkdir_p(dir, mode: 0o700)
        Dir.mktmpdir('build-', dir) do |tmp|
          FileUtils.mkdir_p(File.join(tmp, 'experiments'))
          FILES.each { |name| FileUtils.cp(File.join(ROOT, name), File.join(tmp, name)) }
          compile(tmp)
          File.rename(File.join(tmp, '.lake/build/bin/flow-check'), path)
        end
        path
      end

      def fingerprint
        digest = Digest::SHA256.new
        FILES.each { |name| digest << name << "\0" << File.binread(File.join(ROOT, name)) << "\0" }
        digest.hexdigest
      end

      def compile(dir)
        output, status = Open3.capture2e('lake', 'build', chdir: dir)
        raise Error, "Lean build failed: #{output.strip}" unless status.success?
      rescue Errno::ENOENT
        raise Error, '--lean requires Lake (Lean 4.24.0) for the first build or --lean=PATH to a built checker'
      end
    end
  end
end
