import SSMOriginalJoint143Validation

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

namespace AASC.SMOriginalConditional144

section Physical

open AASCKleinGordon AASCSemanticExhaustion TopologicalSpace
open AASCMetricConstruction AASCMetricConstruction.SRIntegration
open AASCKleinGordon.CanonicalLicensing AASCKleinGordon.CanonicalLicensing.SRIntegration
open AASCKleinGordon.OperationalSR
open AASCKleinGordon.StructuralSM.PhysicalConnection AASCKleinGordon.StructuralSM.RetainedSource
open AASCKleinGordon.StructuralSM.PhysicalOperative
open AASCKleinGordon.StructuralSM.PhysicalOperative.PreDispatch136
open SSMOriginalReceivingRawResponseGrammar

variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)
  (I : Type) [Fintype I] [DecidableEq I]
  (z : AASCKleinGordon.StructuralSM.GenerationPacket.EdgePhases I) (F : AASCKleinGordon.StructuralSM.GenerationPacket.OriginalFamilyBasis I)
  (μ : {r : ℝ // 0 < r}) (j : Fin (n+1)) (t : Set.Icc (0 : ℝ) 1)
  (hp : markedPoint a s Ω n I z F μ j t ∈ Ω)

local notation "X" => atMarkedSite a s Ω n I z F μ j t hp
local notation "Y" => extendedEndpoint a s Ω n I X

/-- On every old licensed temporal interval the labelled physical comparison
    and both restrictions execute. The very same full restricted network is
    obtained on the two sides. This uses the original temporal operation. -/
theorem marked_common_interval (lo hi : ℝ) (hlo : 0 ≤ lo) (ordered : lo ≤ hi) (hhi : hi ≤ 1) :
    rawFieldExecute a s Ω n I (.compare fieldEntryProbe (1/2)) X = some Y ∧
    ∃ net, networkOperation a s Ω n (.restrict lo hi) (X).base.old = some net ∧
      networkOperation a s Ω n (.restrict lo hi) (Y).base.old = some net := by
  have old : (X).base.old.data.lo ≤ lo ∧ lo ≤ hi ∧ hi ≤ (X).base.old.data.hi :=
    ⟨hlo, ordered, hhi⟩
  have new : (Y).base.old.data.lo ≤ lo ∧ lo ≤ hi ∧ hi ≤ (Y).base.old.data.hi := by
    refine ⟨hlo, ordered, ?_⟩
    change hi ≤ (1 : ℝ) + 1/2
    linarith
  refine ⟨marked_comparison_step a s Ω n I z F μ j t hp, ?_⟩
  simp only [networkOperation, networkDataOperation]
  rewrite [if_pos old, if_pos new]
  exact ⟨_, rfl, rfl⟩

/-- An actual interval on the extended network lies outside the old domain.
    This exhibits the limit of the preceding temporal agreement on these very
    two physical states; the excluded operation is the OLD temporal restriction. -/
theorem marked_new_interval :
    networkOperation a s Ω n (.restrict 1 (3/2)) (X).base.old = none ∧
    ∃ net, networkOperation a s Ω n (.restrict 1 (3/2)) (Y).base.old = some net := by
  have old : ¬ ((X).base.old.data.lo ≤ 1 ∧ (1 : ℝ) ≤ 3/2 ∧ 3/2 ≤ (X).base.old.data.hi) := by
    change ¬ ((0 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 3/2 ∧ (3/2 : ℝ) ≤ 1)
    norm_num
  have new : (Y).base.old.data.lo ≤ 1 ∧ (1 : ℝ) ≤ 3/2 ∧ 3/2 ≤ (Y).base.old.data.hi := by
    change (0 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 3/2 ∧ (3/2 : ℝ) ≤ 1 + 1/2
    norm_num
  simp only [networkOperation, networkDataOperation]
  rewrite [if_neg old, if_pos new]
  exact ⟨rfl, _, rfl⟩

end Physical

open AASC.SMA5 AASC.SMA6 AASC.SMPreparedSource AASC.SMA4Origin AASC.SMA4Retention
open AASC.SMChargeAttachment AASC.SMAbelianAction AASC.SMAuthoritativeRatio
open AASC.SMLatticeSource AASC.SMLatticeResidual AASC.SMLatticeComparison
open AASC.SMLatticeContinuation AASC.SMOriginalQualifiedPhaseInterpreter072
open AASC.SMOriginalContinuationSite AASC.SMOriginal687NativeOccurrence065
open AASC.SMOriginalSourceAssemblyNative066 AASC.SMOriginalMemberFramePath067

variable {I : Type} {D : I} {y : OriginalYD I D}
  {d : OriginalPreparation y} {o : AASC.SMCharacterOperation.OriginalOperations d.particles}
  (w : CurrentOwner d o)

section Admission

local notation "P" => programme w.base
local notation "S" => state w.base
local notation "E" => encoding w.base
local notation "L" => latticeProgramme w.base
local notation "Pack" => baselinePacket P S E L w.J w.dSchema w.baseline
local notation "Perf" => NativePerformance P S E L w.J w.value w.a w.sectors w.product w.coupled w.dSchema w.nativeLattice
local notation "Before" => beforeSource P S E L w.J
local notation "After" => afterSource P S E L w.J
local notation "BN" => beforeNative P S E L w.J w.value w.a w.sectors w.product w.coupled w.dSchema w.nativeLattice
local notation "AN" => afterNative P S E L w.J w.value w.a w.sectors w.product w.coupled w.dSchema w.nativeLattice

@[reducible]
def Admission := Σ r : w.dSchema.Request w.baseline, w.dSchema.Domain w.baseline r

def admissionOf (u : Perf) : Admission w := ⟨u.request,u.domain⟩

/-- The four original native lifts cover each attained dependent PAIR. There
    is no quotient of domain receipts, no global selection of performances,
    and no assumption that the type of such pairs is inhabited. -/
theorem exact_admission_coverage : Function.Surjective (admissionOf w) := by
  rintro ⟨r,h⟩
  obtain ⟨u, hr, hh⟩ := every_original_admitted_continuation_has_native_performance
    P S E L w.J w.value w.a w.sectors w.product w.coupled w.dSchema w.nativeLattice r h
  exact ⟨u, Sigma.ext hr hh⟩

/-- Equivalence of two UNIVERSAL laws, without assuming either law.
    Reconstruction on the reverse leg uses all four lifts of one performance at
    each request's very same Type-valued domain receipt. -/
theorem source_law_iff_native_law :
    (∀ x : Admission w, Before (Pack x.1 x.2) ↔ After (Pack x.1 x.2)) ↔
      (∀ u : Perf, BN u ↔ AN u) := by
  have before (u : Perf) : Before (Pack u.request u.domain) ↔ BN u :=
    before_native_is_original_source_comparison P S E L w.J
      w.value w.a w.sectors w.product w.coupled w.dSchema w.nativeLattice u
  have after (u : Perf) : After (Pack u.request u.domain) ↔ AN u :=
    after_native_is_original_source_comparison P S E L w.J
      w.value w.a w.sectors w.product w.coupled w.dSchema w.nativeLattice u
  constructor
  · intro law u
    exact (before u).symm.trans ((law (admissionOf w u)).trans (after u))
  · intro law x
    obtain ⟨u,rfl⟩ := exact_admission_coverage w x
    exact (before u).trans ((law u).trans (after u).symm)

/-- Apply the qualified owner's source law, retaining any supplied original
    key while allowing independent native lifts of the same packet. -/
theorem qualified_law_at_key (x : Admission w) :
    ∃ u : Perf, admissionOf w u = x ∧ (BN u ↔ AN u) ∧
      ∀ v : Perf, admissionOf w v = x → (BN u ↔ AN v) := by
  obtain ⟨u,h⟩ := exact_admission_coverage w x
  have law := (source_law_iff_native_law w).mp
    (fun k => (w.qualification.sr3 .deformation).2 k.1 k.2)
  exact ⟨u,h,law u,fun v hv => AASC.SMOriginalGovernance139.comparison_across_performances
    w u v (h.trans hv.symm)⟩

end Admission

section Restriction

variable {U V A B : y.roles.Domain} {p : y.a1.Presentation U} {q : y.a1.Presentation V}
  (g : A1SourceArrow y.a1 U V p q) (j : y.a1.Interface A B) (k : y.roles.continuation A B)
  (a : y.a1.Presentation A) (b : y.a1.Presentation B)

/-- Given the original input arrow, any native restriction to the specified
    interface, continuation and presentations forces both support and every
    reader condition at the output, via the actual component occurrences. -/
theorem necessary_restriction
    (r : w.base.operations.ResD g.interface g.continuation p q j k a b) :
    y.a1.supports j k ∧ A1Preserves (y.a1.values j) (y.a1.sourceReading j a) (y.a1.targetReading j b) := by
  let out := restrictArrow w.base.operations (receive (y := y) g) r
  exact ⟨out.supported,out.preserves⟩

/-- A failed output guard rules out ALL receipts at the exact tested tuple.
    This is an implication on source data, without a decidable domain test. -/
theorem failed_guard_excludes_restriction
    (fail : ¬ (y.a1.supports j k ∧ A1Preserves (y.a1.values j)
      (y.a1.sourceReading j a) (y.a1.targetReading j b))) :
    ¬ Nonempty (w.base.operations.ResD g.interface g.continuation p q j k a b) :=
  fun ⟨r⟩ => fail (necessary_restriction w g j k a b r)

theorem strict_change_excludes_restriction
    (changed : (y.a1.sourceReading j a).classification ≠ (y.a1.targetReading j b).classification ∨
      (y.a1.sourceReading j a).standing ≠ (y.a1.targetReading j b).standing) :
    ¬ Nonempty (w.base.operations.ResD g.interface g.continuation p q j k a b) := by
  apply failed_guard_excludes_restriction w g j k a b
  rintro ⟨_,preserved⟩
  rcases changed with hc | hs
  · exact hc preserved.2.2.2.2.2.1
  · exact hs preserved.2.2.2.2.2.2

end Restriction

section Paths

variable (u : GeneratedUse w.base)

/-- A positive-length chain on one original generated test. Every link stores
    its own source restriction; neither reflexivity nor a direct composite
    licence is postulated. -/
inductive LicensedChain (w : CurrentOwner d o) (u : GeneratedUse w.base) :
    Fin u.test.edgeCount → Fin u.test.edgeCount → Type where
  | one (l : RestrictionLicence u) : LicensedChain w u l.input l.output
  | snoc {i : Fin u.test.edgeCount} (l : RestrictionLicence u)
      (earlier : LicensedChain w u i l.input) : LicensedChain w u i l.output

@[reducible]
def CanonicalAt (i : Fin u.test.edgeCount) :=
  A1SourceArrow (canonicalSite y) (u.test.region (u.test.start i)) (u.test.region (u.test.finish i))
    (u.assembly.presentation (u.test.start i)) (u.assembly.presentation (u.test.finish i))

/-- Execute the next actual ResD on the PREVIOUS computed receiving arrow.
    Only the interface and continuation indices in the receipt need transport. -/
def advance (l : RestrictionLicence u) (prev : CanonicalAt w u l.input)
    (hi : prev.interface = (u.arrow l.input).interface)
    (hk : prev.continuation = (u.arrow l.input).continuation) : CanonicalAt w u l.output := by
  apply restrictArrow w.base.operations prev (j := (u.arrow l.output).interface)
    (l := (u.arrow l.output).continuation)
  rw [hi,hk]
  exact l.native

def evaluateChain {i j : Fin u.test.edgeCount} (chain : LicensedChain w u i j) :
    { g : CanonicalAt w u j // g = receive (y := y) (u.arrow j) } := by
  induction chain with
  | one l => exact ⟨l.canonical,l.canonical_projection_commutes⟩
  | snoc l _ ih =>
    let hi := congrArg (fun g : CanonicalAt w u l.input => g.interface) ih.property
    let hk := congrArg (fun g : CanonicalAt w u l.input => g.continuation) ih.property
    refine ⟨advance w u l ih.val hi hk,?_⟩
    apply canonical_arrow_ext (y := y) <;> rfl

theorem paths_agree_at_output {i j k : Fin u.test.edgeCount}
    (left : LicensedChain w u i k) (right : LicensedChain w u j k) :
    (evaluateChain w u left).val = (evaluateChain w u right).val :=
  (evaluateChain w u left).property.trans (evaluateChain w u right).property.symm

/-- The original endpoint arrow and its Type-valued omega are supplied by the
    generated assembly. Lift the computed endpoint with precisely that omega
    and recover the WHOLE original arrow at this edge. -/
def liftChainEndpoint {i j : Fin u.test.edgeCount} (chain : LicensedChain w u i j) :
    {g : A1SourceArrow y.a1 (u.test.region (u.test.start j)) (u.test.region (u.test.finish j))
      (u.assembly.presentation (u.test.start j)) (u.assembly.presentation (u.test.finish j)) //
      g = u.arrow j} := by
  obtain ⟨thin,same⟩ := evaluateChain w u chain
  subst thin
  refine ⟨AASC.SMOriginalGauge142.liftOriginal (y := y) (receive (y := y) (u.arrow j)) (u.arrow j).omega,?_⟩
  rfl

end Paths

/-- For TWO already invoked original sector restrictions at the same target
    interface and continuation, source and target seven-reader agreement are
    equivalent there. This reflects agreement on this common interface only. -/
theorem restricted_alignment_iff
    {leftOperand rightOperand : AASC.SMOriginalNativeSourceBinding.PSM1Operand y}
    {U V : y.roles.Domain} {common : y.a1.Interface U V} {kappa : y.roles.continuation U V}
    (left : AASC.SMOriginalSectorRestriction.OriginalRestrictionUse leftOperand w.base.operations common kappa)
    (right : AASC.SMOriginalSectorRestriction.OriginalRestrictionUse rightOperand w.base.operations common kappa) :
    A1Preserves (y.a1.values common) (AASC.SMOriginalSectorRestriction.sourceReadingAt left)
      (AASC.SMOriginalSectorRestriction.sourceReadingAt right) ↔
    A1Preserves (y.a1.values common) (AASC.SMOriginalSectorRestriction.targetReadingAt left)
      (AASC.SMOriginalSectorRestriction.targetReadingAt right) := by
  constructor
  · exact AASC.SMOriginalNeutralRequest.gpd_refinement_derives_target_square w.base.operations left right
  · intro agree
    have l := AASC.SMOriginalSectorRestriction.invoked_original_restriction_preserves left
    have r := AASC.SMOriginalSectorRestriction.invoked_original_restriction_preserves right
    exact original_invariants_are_transitive _ _ _ _
      (original_invariants_are_transitive _ _ _ _ l agree)
      (AASC.SMOriginalSectorRestriction.original_invariants_are_symmetric _ r)

end AASC.SMOriginalConditional144

#check AASC.SMOriginalConditional144.marked_common_interval
#print axioms AASC.SMOriginalConditional144.marked_common_interval
#check AASC.SMOriginalConditional144.marked_new_interval
#print axioms AASC.SMOriginalConditional144.marked_new_interval
#check AASC.SMOriginalConditional144.Admission
#print axioms AASC.SMOriginalConditional144.Admission
#check AASC.SMOriginalConditional144.admissionOf
#print axioms AASC.SMOriginalConditional144.admissionOf
#check AASC.SMOriginalConditional144.exact_admission_coverage
#print axioms AASC.SMOriginalConditional144.exact_admission_coverage
#check AASC.SMOriginalConditional144.source_law_iff_native_law
#print axioms AASC.SMOriginalConditional144.source_law_iff_native_law
#check AASC.SMOriginalConditional144.qualified_law_at_key
#print axioms AASC.SMOriginalConditional144.qualified_law_at_key
#check AASC.SMOriginalConditional144.necessary_restriction
#print axioms AASC.SMOriginalConditional144.necessary_restriction
#check AASC.SMOriginalConditional144.failed_guard_excludes_restriction
#print axioms AASC.SMOriginalConditional144.failed_guard_excludes_restriction
#check AASC.SMOriginalConditional144.strict_change_excludes_restriction
#print axioms AASC.SMOriginalConditional144.strict_change_excludes_restriction
#check AASC.SMOriginalConditional144.LicensedChain
#print axioms AASC.SMOriginalConditional144.LicensedChain
#check AASC.SMOriginalConditional144.CanonicalAt
#print axioms AASC.SMOriginalConditional144.CanonicalAt
#check AASC.SMOriginalConditional144.advance
#print axioms AASC.SMOriginalConditional144.advance
#check AASC.SMOriginalConditional144.evaluateChain
#print axioms AASC.SMOriginalConditional144.evaluateChain
#check AASC.SMOriginalConditional144.paths_agree_at_output
#print axioms AASC.SMOriginalConditional144.paths_agree_at_output
#check AASC.SMOriginalConditional144.liftChainEndpoint
#print axioms AASC.SMOriginalConditional144.liftChainEndpoint
#check AASC.SMOriginalConditional144.restricted_alignment_iff
#print axioms AASC.SMOriginalConditional144.restricted_alignment_iff
