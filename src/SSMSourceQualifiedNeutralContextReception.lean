import SSMRetainedNeutralReceiverAction
import SSMSourceQualifiedOriginalUseReception

/-! Complete-context induction for a fixed original apparatus ledger.
The internal induction receives literal raw equality and direct reader
equalities. The external coefficient construction in the successor derives
these equalities; no whole-context classifier is a physical premise here.
All old/native/metric partial operations retain the fixed family packet.
-/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.SourceQualified.FamilyReflection
open AASCSemanticExhaustion KGQuantum W9 TopologicalSpace
open AASCMetricConstruction AASCMetricConstruction.SRIntegration AASC.KernelReference
open AASCKleinGordon.CanonicalLicensing
open AASCKleinGordon.CanonicalLicensing.SRIntegration
open AASCKleinGordon.OperationalSR GenerationPacket RetainedSource
attribute [local instance] Classical.propDecidable KGInnerCarrier.normed KGInnerCarrier.innerSpace
variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)
variable (I : Type) [Fintype I] [DecidableEq I]

theorem actual_raw_and_initial_readers_receive_complete_context
    (law : LocalLaw.LocalLawParameters) (x y : NeutralSource a s Ω n I)
    (raw : neutralToRaw a s Ω n I x = neutralToRaw a s Ω n I y)
    (readers : ∀ q,neutralObserve a s Ω n I law x q = neutralObserve a s Ω n I law y q) :
    ∀ q,neutralCompleteObserve a s Ω n I law x q = neutralCompleteObserve a s Ω n I law y q := by
  intro context
  induction context generalizing x y with
  | original question => exact readers question
  | domain op =>
      change (neutralExecute a s Ω n I op x).isSome = (neutralExecute a s Ω n I op y).isSome
      simp only [neutralExecute,Option.isSome_map,raw]
  | after op context ih =>
      change (neutralExecute a s Ω n I op x).map
        (fun r => neutralCompleteObserve a s Ω n I law r context) =
        (neutralExecute a s Ω n I op y).map
        (fun r => neutralCompleteObserve a s Ω n I law r context)
      simp only [neutralExecute,Option.map_map,Function.comp_def]
      rw [raw]
      cases h : execute a s Ω n I op (neutralToRaw a s Ω n I y) with
      | none => rfl
      | some r =>
          simp only [Option.map_some]
          apply congrArg some
          have coeff := congrArg RawDiagramSource.coefficients raw
          have nextRaw : neutralToRaw a s Ω n I {x with native:=r.native,old:=r.old} =
              neutralToRaw a s Ω n I {y with native:=r.native,old:=r.old} := by
            change RawDiagramSource.mk r.native r.old _ = RawDiagramSource.mk r.native r.old _
            exact congrArg (RawDiagramSource.mk r.native r.old) coeff
          apply ih _ _ nextRaw
          intro q
          cases q with
          | base q =>
              change completeObserve a s Ω n I law (neutralToRaw a s Ω n I _) q =
                completeObserve a s Ω n I law (neutralToRaw a s Ω n I _) q
              rw [nextRaw]
          | family expression => exact readers (.family expression)
          | weinberg => exact readers .weinberg
          | mass => exact readers .mass
          | parameters => exact readers .parameters
          | propagation L E => exact readers (.propagation L E)

theorem actual_raw_and_initial_readers_receive_same_quotient
    (law : LocalLaw.LocalLawParameters) (x y : NeutralSource a s Ω n I)
    (raw : neutralToRaw a s Ω n I x = neutralToRaw a s Ω n I y)
    (readers : ∀ q,neutralObserve a s Ω n I law x q = neutralObserve a s Ω n I law y q) :
    neutralPresent a s Ω n I law x = neutralPresent a s Ω n I law y :=
  (ContextualQuotient.classify_eq_iff _ _ _).mpr
    (actual_raw_and_initial_readers_receive_complete_context a s Ω n I law x y raw readers)

end AASCKleinGordon.StructuralSM.SourceQualified.FamilyReflection
