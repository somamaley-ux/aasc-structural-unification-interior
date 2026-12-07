import SSMRetainedSourceObservations
import SSMSourceQualifiedFiveUnitaryStabilizer

/-! Concrete whole-five-arrow lift on the actual minimal charged/apparatus
source. Exact old and native records are spectators. Charged coordinates
co-transform; this is a consumer/action between presentations, not equality of
their fixed-coordinate readouts. No richer kappa/theta/root attachment is
silently added, and no all-U original physical licence is inferred. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.RetainedSource

open AASCSemanticExhaustion KGQuantum W9 TopologicalSpace
open AASCMetricConstruction AASC.KernelReference
open SourceQualified.Stabilizer
open SSMOriginalSourceRawPreparation SSMOriginalSourceRawAdmission
attribute [local instance] Classical.propDecidable KGInnerCarrier.normed KGInnerCarrier.innerSpace
variable {I : Type} [Fintype I] [DecidableEq I]

def chargedMatrixAction (L R : unitary (Matrix I I ℂ)) (Y : Matrix I I ℂ) : Matrix I I ℂ :=
  (L : Matrix I I ℂ) * Y * star (R : Matrix I I ℂ)

def chargedFiveAct (g : FiveUnitaryCoefficientGroup I) (Y : ChargedSM.YukawaParameters I) :
    ChargedSM.YukawaParameters I where
  up := chargedMatrixAction g.1.1 g.1.2.1 Y.up
  down := chargedMatrixAction g.1.1 g.1.2.2 Y.down
  chargedLepton := chargedMatrixAction g.2.1 g.2.2 Y.chargedLepton

theorem chargedFiveAct_one (Y : ChargedSM.YukawaParameters I) : chargedFiveAct 1 Y = Y := by
  cases Y
  simp [chargedFiveAct, chargedMatrixAction]

theorem chargedFiveAct_mul (g h : FiveUnitaryCoefficientGroup I)
    (Y : ChargedSM.YukawaParameters I) :
    chargedFiveAct (g*h) Y = chargedFiveAct g (chargedFiveAct h Y) := by
  cases Y
  simp [chargedFiveAct, chargedMatrixAction, Matrix.star_mul, mul_assoc]

variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)

def rawFiveAction (g : FiveUnitaryCoefficientGroup I) (x : RawDiagramSource a s Ω n I) :
    RawDiagramSource a s Ω n I := {x with coefficients := chargedFiveAct g x.coefficients}

theorem rawFiveAction_one (x : RawDiagramSource a s Ω n I) : rawFiveAction a s Ω n 1 x = x := by
  simp [rawFiveAction, chargedFiveAct_one]

theorem rawFiveAction_mul (g h : FiveUnitaryCoefficientGroup I) (x : RawDiagramSource a s Ω n I) :
    rawFiveAction a s Ω n (g*h) x = rawFiveAction a s Ω n g (rawFiveAction a s Ω n h x) := by
  simp [rawFiveAction, chargedFiveAct_mul]

theorem actual_five_lift_retains_both_sources (g : FiveUnitaryCoefficientGroup I)
    (x : RawDiagramSource a s Ω n I) :
    (rawFiveAction a s Ω n g x).old = x.old ∧
    (rawFiveAction a s Ω n g x).native = x.native ∧
    currentMetric a s Ω n I (rawFiveAction a s Ω n g x) = currentMetric a s Ω n I x :=
  ⟨rfl,rfl,rfl⟩

theorem actual_five_lift_gate_exact (g : FiveUnitaryCoefficientGroup I)
    (x : RawDiagramSource a s Ω n I) :
    sourceGate a s Ω n I (rawFiveAction a s Ω n g x) ↔ sourceGate a s Ω n I x := Iff.rfl

theorem actual_five_lift_operation_square (g : FiveUnitaryCoefficientGroup I)
    (op : SourceOperation Ω n) (x : RawDiagramSource a s Ω n I) :
    execute a s Ω n I op (rawFiveAction a s Ω n g x) =
      (execute a s Ω n I op x).map (rawFiveAction a s Ω n g) := by
  cases op with
  | old operation =>
    cases h : AASCKleinGordon.OperationalSR.networkOperation a s Ω n operation x.old <;>
      simp [execute, rawFiveAction, h]
  | native word =>
    simp only [execute, rawFiveAction]
    split_ifs <;> rfl
  | varyMetric K =>
    simp only [execute, rawFiveAction]
    split_ifs <;> rfl

theorem actual_five_lift_domain_exact (g : FiveUnitaryCoefficientGroup I)
    (op : SourceOperation Ω n) (x : RawDiagramSource a s Ω n I) :
    (execute a s Ω n I op (rawFiveAction a s Ω n g x)).isSome =
      (execute a s Ω n I op x).isSome := by
  rw [actual_five_lift_operation_square]
  simp

end AASCKleinGordon.StructuralSM.RetainedSource
