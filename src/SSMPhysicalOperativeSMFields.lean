import SSMPhysicalOperativeAffineSource
import SSMPhysicalSameEHCurvatureReadout
import Mathlib.Algebra.Group.Prod

/-! Concrete color/weak/U(1) connection response on the existing native/old
Base, retaining the actual neutral source cargo. Current metric readout uses
the UPDATED old source, not a frozen spectator copy of the initial metric. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.PhysicalOperative
open AASCKleinGordon AASCSemanticExhaustion TopologicalSpace
open AASCKleinGordon.StructuralSM.PhysicalConnection
open AASCKleinGordon.StructuralSM.RetainedSource
open SSMOriginalReceivingRawResponseGrammar

abbrev PhysicalConnectionRing := ColorMatrix × (WeakMatrix × ℂ)
abbrev PhysicalFieldResponse := ConnectionResponse (Fin 4) PhysicalConnectionRing

def physicalResponse (A : SMConnectionJet) : PhysicalFieldResponse :=
  (fun i => (A.color.value i, A.weak.value i, A.abelian.value i),
   fun i j => (A.color.derivative i j, A.weak.derivative i j, A.abelian.derivative i j))

def responseConnection (x : PhysicalFieldResponse) : SMConnectionJet where
  color := ⟨fun i => (x.1 i).1, fun i j => (x.2 i j).1⟩
  weak := ⟨fun i => (x.1 i).2.1, fun i j => (x.2 i j).2.1⟩
  abelian := ⟨fun i => (x.1 i).2.2, fun i j => (x.2 i j).2.2⟩

theorem actual_connection_response_readback (A : SMConnectionJet) :
    responseConnection (physicalResponse A) = A := by
  cases A
  rfl

theorem actual_full_response_readback (x : PhysicalFieldResponse) :
    physicalResponse (responseConnection x) = x := rfl

def physicalFrame (G : SMFrameJet) : FrameJet (Fin 4) PhysicalConnectionRing where
  frame := MulEquiv.prodUnits.symm
    (colorUnit G.value, MulEquiv.prodUnits.symm (weakUnit G.value, abelianUnit G.value))
  first i := (G.colorFirst i, G.weakFirst i, G.abelianFirst i)
  second i j := (G.colorSecond i j, G.weakSecond i j, G.abelianSecond i j)
  schwarz i j := by rw [G.colorSchwarz i j, G.weakSchwarz i j, G.abelianSchwarz i j]

theorem actual_physical_connection_jet_square (G : SMFrameJet) (A : SMConnectionJet) :
    physicalResponse (transformSMConnection G A) =
      jetResponse (transformConnection (physicalFrame G) (responseJet (physicalResponse A))) := rfl

theorem actual_physical_connection_affine_square (G : SMFrameJet) (A : SMConnectionJet) :
    frameResponseAffine (physicalFrame G) (physicalResponse A) =
      physicalResponse (transformSMConnection G A) := by
  rw [actual_physical_connection_jet_square, actual_entire_connection_jet_is_affine]
  rfl

theorem actual_unpacked_connection_affine_square (G : SMFrameJet) (x : PhysicalFieldResponse) :
    responseConnection (frameResponseAffine (physicalFrame G) x) =
      transformSMConnection G (responseConnection x) := by
  have receipt := actual_physical_connection_affine_square G (responseConnection x)
  rw [actual_full_response_readback] at receipt
  exact (congrArg responseConnection receipt).trans (actual_connection_response_readback _)

variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)
variable (I : Type) [Fintype I] [DecidableEq I]

abbrev PhysicalSource := RawSource a s Ω n PhysicalFieldResponse (NeutralSource a s Ω n I)

def fromNeutralField (x : NeutralSource a s Ω n I) (A : SMConnectionJet) :
    PhysicalSource a s Ω n I :=
  ⟨fromRetained a s Ω n (neutralToRaw a s Ω n I x), x, physicalResponse A⟩

def currentNeutral (x : PhysicalSource a s Ω n I) : NeutralSource a s Ω n I :=
  {x.retained with native := x.base.native, old := x.base.old}

theorem actual_initial_neutral_readback (x : NeutralSource a s Ω n I) (A : SMConnectionJet) :
    currentNeutral a s Ω n I (fromNeutralField a s Ω n I x A) = x := rfl

theorem actual_initial_field_readback (x : NeutralSource a s Ω n I) (A : SMConnectionJet) :
    responseConnection (fromNeutralField a s Ω n I x A).response = A :=
  actual_connection_response_readback A

def physicalFieldReadout (law : LocalLaw.LocalLawParameters)
    (x : PhysicalSource a s Ω n I) (p : CoordinatePoint) : ℝ :=
  sourceCurvatureReadout a s Ω n I law (currentNeutral a s Ω n I x) p
    (responseConnection x.response)

theorem actual_readout_uses_current_original_eh (law : LocalLaw.LocalLawParameters)
    (x : PhysicalSource a s Ω n I) (p : CoordinatePoint) :
    physicalFieldReadout a s Ω n I law x p =
      metricCurvatureReadout law.gaugeCoefficient
        (originalEHActMetric x.base.old.data.metric.val p) (responseConnection x.response) := rfl

theorem actual_operative_gauge_readout_square (law : LocalLaw.LocalLawParameters)
    (G : SMFrameJet) (x : PhysicalSource a s Ω n I) (p : CoordinatePoint) :
    physicalFieldReadout a s Ω n I law
        (changeFrame a s Ω n (Fin 4) PhysicalConnectionRing (NeutralSource a s Ω n I)
          (physicalFrame G) x) p = physicalFieldReadout a s Ω n I law x p := by
  change sourceCurvatureReadout a s Ω n I law (currentNeutral a s Ω n I x) p
      (responseConnection (frameResponseAffine (physicalFrame G) x.response)) = _
  rw [actual_unpacked_connection_affine_square]
  exact actual_source_curvature_gauge_invariant a s Ω n I law
    (currentNeutral a s Ω n I x) p G (responseConnection x.response)

end AASCKleinGordon.StructuralSM.PhysicalOperative
