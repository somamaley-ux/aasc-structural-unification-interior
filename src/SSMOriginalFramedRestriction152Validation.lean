import SSMOriginalAssignedFibre151Validation
import SSMGradedGaugeWholeKernel

/-! Graph transport with the orientation convention of BCRS-2C, Theorem 4.1
(p. 13), and CSP-C, equations (12)–(14) (p. 8). A link from u to v transforms
by the gauge at v on the left and the inverse gauge at u on the right. The
admission predicate below concerns the complete path on an individual
configuration. No concatenated walk acquires a physical licence by syntax. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

namespace AASC.SMOriginalFramedRestriction152

inductive Walk {V : Type} (E : V → V → Type) : V → V → Type where
  | nil (v : V) : Walk E v v
  | forward {r u v : V} (prior : Walk E r u) (edge : E u v) : Walk E r v
  | backward {r u v : V} (prior : Walk E r v) (edge : E u v) : Walk E r u

structure Connection {V : Type} (E : V → V → Type) (G : Type) where
  link : {u v : V} → E u v → G

variable {V G : Type} {E : V → V → Type} [Group G]

def transport (A : Connection E G) : {u v : V} → Walk E u v → G
  | _, _, .nil _ => 1
  | _, _, .forward w e => A.link e * transport A w
  | _, _, .backward w e => (A.link e)⁻¹ * transport A w

def Covariant (A C : Connection E G) (h : V → G) : Prop :=
  ∀ {u v} (e : E u v), C.link e = h v * A.link e * (h u)⁻¹

theorem path_covariance {A C : Connection E G} {h : V → G}
    (law : Covariant A C h) {u v : V} (w : Walk E u v) :
    transport C w = h v * transport A w * (h u)⁻¹ := by
  induction w with
  | nil => simp [transport]
  | forward prior edge ih =>
    simp only [transport]
    rw [law edge, ih]
    group
  | backward prior edge ih =>
    simp only [transport]
    rw [law edge, ih]
    group

/-- Full invertible open transport detects exactly the residual endpoint
    factor when the original anchor is fixed. -/
theorem anchored_equal_iff_fixed {A C : Connection E G} {h : V → G}
    (law : Covariant A C h) {u v : V} (fixed : h u = 1) (w : Walk E u v) :
    transport C w = transport A w ↔ h v = 1 := by
  rw [path_covariance law w, fixed, inv_one, mul_one]
  constructor
  · intro same
    have eq : h v * transport A w = 1 * transport A w := by simpa using same
    exact mul_right_cancel eq
  · rintro hv
    simp [hv]

def gaugeOrbit (E : V → V → Type) (G : Type) [Group G] (boundary : Set V) :
    Setoid (Connection E G) where
  r A C := ∃ h : V → G, (∀ v ∈ boundary, h v = 1) ∧ Covariant A C h
  iseqv := by
    constructor
    · intro A
      refine ⟨fun _ => 1, fun _ _ => rfl, ?_⟩
      intro u v e
      simp
    · intro A C eq
      rcases eq with ⟨h, fixed, law⟩
      refine ⟨fun v => (h v)⁻¹, ?_, ?_⟩
      · intro v hv
        simp [fixed v hv]
      · intro u v e
        rw [law e]
        group
    · intro A C D ac cd
      rcases ac with ⟨h, fixedH, first⟩
      rcases cd with ⟨k, fixedK, second⟩
      refine ⟨fun v => k v * h v, ?_, ?_⟩
      · intro v hv
        simp [fixedH v hv, fixedK v hv]
      · intro u v e
        rw [second e, first e]
        group

structure Region {V : Type} (E : V → V → Type) where
  vertices : Set V
  retain : {u v : vertices} → E u.val v.val → Prop

abbrev Region.Edge (R : Region E) (u v : R.vertices) :=
  {e : E u.val v.val // R.retain (u := u) (v := v) e}

def restrictConnection (R : Region E) (A : Connection E G) : Connection R.Edge G where
  link e := A.link e.val

structure AnchorLeg {V : Type} (E : V → V → Type) (G : Type) (old : Set V) (v : V) where
  root : V
  anchored : root ∈ old
  path : Walk E root v
  value : G

structure Frames (R : Region E) (G : Type) (old : Set V) (boundary : Set R.vertices) where
  licensed : Connection E G → {u v : V} → Walk E u v → Prop
  leg : (v : R.vertices) → v ∈ boundary → v.val ∉ old → AnchorLeg E G old v.val

variable {R : Region E} {old : Set V} {boundary : Set R.vertices}

def Compatible (F : Frames R G old boundary) (A : Connection E G) : Prop :=
  ∀ (v : R.vertices) (hv : v ∈ boundary) (newVertex : v.val ∉ old),
    let leg := F.leg v hv newVertex
    F.licensed A leg.path ∧ transport A leg.path = leg.value

abbrev framedOrbit (F : Frames R G old boundary) :
    Setoid {A : Connection E G // Compatible F A} :=
  Setoid.comap Subtype.val (gaugeOrbit E G old)

/-- On the admitted, individually framed subdomain the original gauge witness
    restricts to one fixing the regional boundary. Old boundary vertices use
    the original fixation. Newly exposed vertices use the identical anchored
    path and its individually retained transport on both configurations. -/
def framedRestriction (F : Frames R G old boundary) :
    Quotient (framedOrbit F) → Quotient (gaugeOrbit R.Edge G boundary) :=
  Quotient.map (fun A : {A : Connection E G // Compatible F A} => restrictConnection R A.val) (by
    intro A C eq
    rcases eq with ⟨h, fixed, law⟩
    refine ⟨fun v => h v.val, ?_, ?_⟩
    · intro v hv
      by_cases wasFixed : v.val ∈ old
      · exact fixed v.val wasFixed
      · let leg := F.leg v hv wasFixed
        apply (anchored_equal_iff_fixed law (fixed leg.root leg.anchored) leg.path).mp
        exact (C.property v hv wasFixed).2.trans (A.property v hv wasFixed).2.symm
    · intro u v e
      exact law e.val)

theorem framedRestriction_readback (F : Frames R G old boundary)
    (A : Connection E G) (compatible : Compatible F A) :
    framedRestriction F (Quotient.mk (framedOrbit F) ⟨A,compatible⟩) =
      Quotient.mk (gaugeOrbit R.Edge G boundary) (restrictConnection R A) := rfl

def forgetFrames (F : Frames R G old boundary) :
    Quotient (framedOrbit F) → Quotient (gaugeOrbit E G old) :=
  Quotient.map Subtype.val (fun _ _ eq => eq)

theorem forgetFrames_injective (F : Frames R G old boundary) :
    Function.Injective (forgetFrames F) := by
  intro x y
  refine Quotient.inductionOn₂ x y ?_
  intro A C eq
  apply Quotient.sound
  exact (Quotient.exact (s := gaugeOrbit E G old) (a := A.val) (b := C.val) (show Quotient.mk (gaugeOrbit E G old) A.val =
    Quotient.mk (gaugeOrbit E G old) C.val from eq))

inductive ChainEdge : Fin 3 → Fin 3 → Type where
  | left : ChainEdge 0 1
  | right : ChainEdge 1 2

abbrev chainBoundary : Set (Fin 3) := {v | v = 0 ∨ v = 2}

def chainRegion : Region ChainEdge where
  vertices := {v | v = 0 ∨ v = 1}
  retain := fun _ => True

/-- Sign links on the oriented chain 0–1–2. A sign at vertex 1 fixes both
    old frames and the full ordered product, but changes the link seen when
    the cut frames 0 and 1. -/
theorem chain_separation :
    ∃ A C : Connection ChainEdge ℤˣ,
      (gaugeOrbit ChainEdge ℤˣ chainBoundary).r A C ∧
      transport C (.forward (.forward (.nil 0) .left) .right) =
        transport A (.forward (.forward (.nil 0) .left) .right) ∧
      Quotient.mk (gaugeOrbit chainRegion.Edge ℤˣ Set.univ) (restrictConnection chainRegion A) ≠
      Quotient.mk (gaugeOrbit chainRegion.Edge ℤˣ Set.univ) (restrictConnection chainRegion C) := by
  let A : Connection ChainEdge ℤˣ := ⟨fun _ => 1⟩
  let h : Fin 3 → ℤˣ := fun v => if v = 1 then -1 else 1
  let C : Connection ChainEdge ℤˣ := ⟨fun {u v} e => h v * A.link e * (h u)⁻¹⟩
  have law : Covariant A C h := by intro u v e; rfl
  have fix0 : h 0 = 1 := by change (if (0 : Fin 3) = 1 then (-1 : ℤˣ) else 1) = 1; decide
  have fix2 : h 2 = 1 := by change (if (2 : Fin 3) = 1 then (-1 : ℤˣ) else 1) = 1; decide
  refine ⟨A,C,⟨h,?_,law⟩,(anchored_equal_iff_fixed law fix0 _).mpr fix2,?_⟩
  · intro v hv
    rcases hv with hv | hv
    · exact hv.symm ▸ fix0
    · exact hv.symm ▸ fix2
  · intro same
    rcases Quotient.exact same with ⟨k, fixed, covariance⟩
    let u : chainRegion.vertices := ⟨0,Or.inl rfl⟩
    let v : chainRegion.vertices := ⟨1,Or.inr rfl⟩
    let edge : chainRegion.Edge u v := ⟨.left,True.intro⟩
    have bad : (-1 : ℤˣ) = 1 := calc
      (-1 : ℤˣ) = (restrictConnection chainRegion C).link edge := by
        change (-1 : ℤˣ) = h 1 * 1 * (h 0)⁻¹
        simp [h,fix0]
      _ = k v * (restrictConnection chainRegion A).link edge * (k u)⁻¹ := covariance edge
      _ = 1 := by simp [fixed v (Set.mem_univ v),fixed u (Set.mem_univ u),A,restrictConnection]
    exact (by decide : (-1 : ℤ) ≠ 1) (congrArg (fun s : ℤˣ => (s : ℤ)) bad)

theorem bare_chain_no_descent :
    ¬ ∃ f : Quotient (gaugeOrbit ChainEdge ℤˣ chainBoundary) →
        Quotient (gaugeOrbit chainRegion.Edge ℤˣ Set.univ),
      ∀ A : Connection ChainEdge ℤˣ,
        f (Quotient.mk (gaugeOrbit ChainEdge ℤˣ chainBoundary) A) =
          Quotient.mk (gaugeOrbit chainRegion.Edge ℤˣ Set.univ) (restrictConnection chainRegion A) := by
  rintro ⟨f,commutes⟩
  obtain ⟨A,C,equivalent,_,separated⟩ := chain_separation
  exact separated ((commutes A).symm.trans ((congrArg f (Quotient.sound equivalent)).trans (commutes C)))

section Physical
open AASCKleinGordon.StructuralSM AASCKleinGordon.StructuralSM.ActualGauge
open AASCKleinGordon.StructuralSM.GradedGauge

/-- Equality is tested as an automorphism of the whole retained physical law
    algebra. This identifies the actual common kernel at the new vertex. -/
theorem anchored_whole_action_kernel_iff (I : Type) [Fintype I] [Nonempty I]
    {A C : Connection E SMGroup} {h : V → SMGroup} (law : Covariant A C h)
    {u v : V} (root : h u ∈ smCommonKernel) (w : Walk E u v) :
    actualRetainedLawAction I (transport C w) = actualRetainedLawAction I (transport A w) ↔
      h v ∈ smCommonKernel := by
  have hr := (actual_retained_action_kernel_iff I (h u)).mpr root
  rw [path_covariance law w, map_mul, map_mul, map_inv, hr, inv_one, mul_one,
    ← actual_retained_action_kernel_iff I (h v)]
  constructor
  · intro eq
    have same : actualRetainedLawAction I (h v) * actualRetainedLawAction I (transport A w) =
        1 * actualRetainedLawAction I (transport A w) := by simpa using eq
    exact mul_right_cancel same
  · intro eq
    simp [eq]

end Physical
end AASC.SMOriginalFramedRestriction152

#check AASC.SMOriginalFramedRestriction152.path_covariance
#print axioms AASC.SMOriginalFramedRestriction152.path_covariance
#check AASC.SMOriginalFramedRestriction152.anchored_equal_iff_fixed
#print axioms AASC.SMOriginalFramedRestriction152.anchored_equal_iff_fixed
#check AASC.SMOriginalFramedRestriction152.framedRestriction
#print axioms AASC.SMOriginalFramedRestriction152.framedRestriction
#check AASC.SMOriginalFramedRestriction152.framedRestriction_readback
#print axioms AASC.SMOriginalFramedRestriction152.framedRestriction_readback
#check AASC.SMOriginalFramedRestriction152.forgetFrames_injective
#print axioms AASC.SMOriginalFramedRestriction152.forgetFrames_injective
#check AASC.SMOriginalFramedRestriction152.chain_separation
#print axioms AASC.SMOriginalFramedRestriction152.chain_separation
#check AASC.SMOriginalFramedRestriction152.bare_chain_no_descent
#print axioms AASC.SMOriginalFramedRestriction152.bare_chain_no_descent
#check AASC.SMOriginalFramedRestriction152.anchored_whole_action_kernel_iff
#print axioms AASC.SMOriginalFramedRestriction152.anchored_whole_action_kernel_iff
