import SSMOriginalReduction165Validation
import SSMOriginalSR3CarrierIncidence

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

namespace AASC.SMOriginalDeclarationEdge166

open AASC.SMA5 AASC.SMA6 AASC.SMPreparedSource AASC.SMChargeAttachment
open AASC.SMA4Origin AASC.SMA4Retention AASC.SMOriginalAlgebraImage
open AASC.SMNativeA6Incidence AASC.SMWholeSourceReader AASC.SMContextAlgebraicReader
open AASC.SMOriginalSR3CarrierIncidence AASC.SMOriginalEdgeRestriction164

variable {I : Type} {D : I} {y : OriginalYD I D}
  {k : OriginalParticleInputs y} {R : ResponseGraphs k}
  (p : Protocol R) (x : AlgRefInput p) (g : SourceContext x.carriers)
  (a : x.carriers.AlgebraIndex) {Z : Type} {C : AbelianRefinement (SourceChargeSite p x g)}
  {schema : OriginalZSchema p x g C Z} {z : Z}

/-- One original deformation declaration already includes the two source
    invocations and both responses at their respective native formations. -/
def deformationEndpoints (v : DeformationDeclaration p x g) :
    ResidualDeclaration p x g × ResidualDeclaration p x g :=
  let pair := NativeComparisonAt.lifted p x g v.comparison
  (⟨leftOccurrence pair,v.leftInvocation⟩,⟨rightOccurrence pair,v.rightInvocation⟩)

theorem deformation_endpoints_readback (v : DeformationDeclaration p x g) :
    (deformationEndpoints p x g v).1.occurrence.witness = v.comparison.leftResponse ∧
    (deformationEndpoints p x g v).2.occurrence.witness = v.comparison.rightResponse ∧
    (deformationEndpoints p x g v).1.invocation = v.leftInvocation ∧
    (deformationEndpoints p x g v).2.invocation = v.rightInvocation :=
  ⟨rfl,rfl,rfl,rfl⟩

/-- Read an endpoint of a code in the existing declarations. The right
    summand reads the indicated side of an issued deformation, irrespective
    of whether its residual endpoint has an independent residual code. -/
def readEndpoint (d : Declarations p x a g C schema z) :
    d.Residual ⊕ (d.Deformation × Bool) → ResidualDeclaration p x g
  | .inl u => d.residual u
  | .inr (u,false) => (deformationEndpoints p x g (d.deformation u)).1
  | .inr (u,true) => (deformationEndpoints p x g (d.deformation u)).2

def atCut {p₀ : Protocol R} {carriers : CarrierData p₀} (ctx : SourceContext carriers)
    (h : Fin ctx.formation.1.edgeCount) (o : Occurrence (nativeReduction ctx.raw)) : Prop :=
  o.input = edgeFormation ctx.formation h ∧
    o.vacuum.context.profile = ctx.actual.vacuum.context.profile ∧
    o.representation = ctx.actual.representation ∧ o.charge = ctx.actual.charge

/-- Only the four actual graph keys are compared. The response is projected
    from the declaration by its code. No response on the cut is assumed. -/
def responseFromEndpoint (d : Declarations p x a g C schema z) (h : Fin g.formation.1.edgeCount)
    (u : d.Residual ⊕ (d.Deformation × Bool))
    (keys : atCut g h (readEndpoint p x g a d u).occurrence) :
    g.raw.response g.actual.vacuum.context.profile (edgeFormation g.formation h)
      g.actual.representation g.actual.charge := by
  let o := (readEndpoint p x g a d u).occurrence
  have w : g.raw.response o.vacuum.context.profile o.input o.representation o.charge := o.witness
  obtain ⟨hi,hv,hr,hc⟩ := keys
  change o.input = edgeFormation g.formation h at hi
  change o.vacuum.context.profile = g.actual.vacuum.context.profile at hv
  change o.representation = g.actual.representation at hr
  change o.charge = g.actual.charge at hc
  simpa only [hi,hv,hr,hc] using w

theorem parent_endpoint_excluded_on_proper_cut (h : Fin g.formation.1.edgeCount)
    (proper : g.formation.1.edgeCount ≠ 1) (o : Occurrence (nativeReduction g.raw))
    (parent : o.input = g.formation) : ¬ atCut g h o :=
  fun keys => edgeFormation_proper g.formation h proper (keys.1.symm.trans parent)

/-- Restrict a declaration inventory by omitting only its residual and
    deformation code families. Every other code and original map is retained. -/
def omitTwoRoles (d : Declarations p x a g C schema z) : Declarations p x a g C schema z :=
  { d with
    Residual := Empty
    residual := fun code => Empty.elim code
    Deformation := Empty
    deformation := fun code => Empty.elim code }

def includeFeature (d : Declarations p x a g C schema z) :
    Feature p x a g (omitTwoRoles p x g a d) → Feature p x a g d
  | .carrier site value => .carrier site value
  | .action u => .action u
  | .subcarrier u => .subcarrier u
  | .directSum u => .directSum u
  | .tensor u => .tensor u
  | .dual u => .dual u
  | .asymmetric u => .asymmetric u
  | .dimension u => .dimension u
  | .multiplicity u => .multiplicity u
  | .charge u => .charge u
  | .anomaly u => .anomaly u
  | .residual u => Empty.elim u
  | .vacuum u => .vacuum u
  | .deformation u => Empty.elim u
  | .parameter u => .parameter u

variable {F : OriginalResidualCarriers (sourcePreparation g) Z}
  {full : OriginalFullV (sourcePreparation g) Z F} (s : FullSource p x g C full)

/-- This is an interface comparison at the very same source context, laws,
    actual reduction and FullV. The incidence of each retained feature is
    pulled back from the old record; there is no additional product role. -/
def restrictedInventory : FullSource p x g C full where
  earlier := s.earlier
  anomalySchema := s.anomalySchema
  declarations := fun b => omitTwoRoles p x g b (s.declarations b)
  ProductIncident := fun sector prod coupled b feature role =>
    s.ProductIncident sector prod coupled b (includeFeature p x g b (s.declarations b) feature) role

theorem restricted_native_modules : sourceModules (restrictedInventory p x g s) = sourceModules s := rfl

theorem retain_product_coverage (sector : s.earlier.SectorLedger) (prod : s.earlier.ProductStatus sector)
    (coupled : s.earlier.CoupledLedger sector) (b : x.carriers.AlgebraIndex)
    (covered : FullKprod s sector prod coupled b) :
    FullKprod (restrictedInventory p x g s) sector prod coupled b :=
  fun feature => covered (includeFeature p x g b (s.declarations b) feature)

theorem restricted_endpoint_codes_empty (b : x.carriers.AlgebraIndex) :
    ¬ Nonempty (((restrictedInventory p x g s).declarations b).Residual ⊕
      (((restrictedInventory p x g s).declarations b).Deformation × Bool)) := by
  rintro ⟨u⟩
  cases u with
  | inl i => exact Empty.elim i
  | inr pair => exact Empty.elim pair.1

/-- Even a fixed source with original carrier-product coverage and recorded
    native modules does not entail issue of one of the two kinds of code.
    The witnessing subinventory above retains the given coverage. -/
theorem coverage_does_not_force_endpoint_issue
    (sector : s.earlier.SectorLedger) (prod : s.earlier.ProductStatus sector)
    (coupled : s.earlier.CoupledLedger sector) (b : x.carriers.AlgebraIndex)
    (covered : FullKprod s sector prod coupled b) :
    ∃ s' : FullSource p x g C full, sourceModules s' = sourceModules s ∧
      (∃ (t : s'.earlier.SectorLedger) (v : s'.earlier.ProductStatus t)
        (c : s'.earlier.CoupledLedger t), FullKprod s' t v c b) ∧
      ¬ Nonempty ((s'.declarations b).Residual ⊕ ((s'.declarations b).Deformation × Bool)) :=
  ⟨restrictedInventory p x g s,restricted_native_modules p x g s,
    ⟨sector,prod,coupled,retain_product_coverage p x g s sector prod coupled b covered⟩,
    restricted_endpoint_codes_empty p x g s b⟩

end AASC.SMOriginalDeclarationEdge166

namespace AASC.SMOriginalMarkedHiggs166

open AASCKleinGordon AASCSemanticExhaustion KGQuantum W9 TopologicalSpace
open AASCKleinGordon.StructuralSM AASCKleinGordon.StructuralSM.RetainedSource
open AASCKleinGordon.StructuralSM.GenerationPacket AASCKleinGordon.StructuralSM.PhysicalOperative
open AASCKleinGordon.StructuralSM.PhysicalConnection AASCKleinGordon.StructuralSM.BosonicJet
open AASCKleinGordon.StructuralSM.SourceQualified.Stabilizer
open AASCMetricConstruction AASCMetricityOriginalAssembly
open SSMOriginalCurrentLawSource SSMOriginalCurrentLawQuestions SSMOriginalCurrentLawCanonical

variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ) (I : Type)
  [Fintype I] [DecidableEq I]

local notation "Src" => SSMOriginalCurrentLawSource.Source a s Ω n I
local notation "Field" => RawFormedFieldSource a s Ω n I
local notation "Five" => FiveUnitaryCoefficientGroup I
local notation "FieldOf" => AASC.SMOriginalCurrentLicense165.preField a s Ω n I
local notation "Act" => AASC.SMOriginalCurrentLicense165.changeSource a s Ω n I
local notation "FieldAct" => AASC.SMOriginalSourceLift164.changeFieldBasis a s Ω n I
local notation "Packet" => AASC.SMOriginalSourceLift164.fieldCoefficients a s Ω n I
local notation "Normalize" => AASC.SMOriginalSourceLift164.normalizedField a s Ω n I
local notation "Basis" => AASC.SMOriginalSourceLift164.fieldBasis a s Ω n I

/-- Reattach a function using its original regularity witness at this exact field point. -/
def reattach (f : Field) (H : CoordinatePoint → HiggsValue)
    (regular : ∀ i, DifferentiableAt ℝ (fun z => H z i) f.point) : Src :=
  ⟨AASC.SMOriginalNetworkInterface147.currentNeutral a s Ω n I f, f.point, f.originalPoint,
    f.potential, ⟨H,regular⟩⟩

theorem reattach_original (x : Src) :
    reattach a s Ω n I (FieldOf x) x.higgs.value x.higgs.regular = x := rfl

private theorem reattach_congr (f j : Field) (H K : CoordinatePoint → HiggsValue)
    (rH : ∀ i, DifferentiableAt ℝ (fun z => H z i) f.point)
    (rK : ∀ i, DifferentiableAt ℝ (fun z => K z i) j.point) (hf : f = j) (hH : H = K) :
    reattach a s Ω n I f H rH = reattach a s Ω n I j K rK := by
  subst j
  subst K
  rfl

theorem complete_attachment (g : Five) (x y : Src) :
    Act g x = y ↔ FieldAct g (FieldOf x) = FieldOf y ∧ x.higgs.value = y.higgs.value := by
  constructor
  · rintro rfl
    exact ⟨rfl,rfl⟩
  · rintro ⟨field, higgs⟩
    exact reattach_congr a s Ω n I (FieldOf (Act g x)) (FieldOf y)
      (Act g x).higgs.value y.higgs.value (Act g x).higgs.regular y.higgs.regular field higgs

/-- Characterize the whole implementing set on the full original EH carrier including its Higgs function. -/
theorem lifted_implementer_iff (law : LocalLaw.LocalLawParameters) (g : Five) (x y : Src) :
    (g ∈ SourceQualified.LiftFamily.implementingMaps (Packet law (FieldOf x)) (Packet law (FieldOf y))
      ∧ Act g x = y) ↔ Normalize (FieldOf x) = Normalize (FieldOf y) ∧
      x.higgs.value = y.higgs.value ∧ g = Basis (FieldOf y) * (Basis (FieldOf x))⁻¹ := by
  have c := AASC.SMOriginalSourceLift164.exact_attached_implementer a s Ω n I law g (FieldOf x) (FieldOf y)
  constructor
  · rintro ⟨packet,full⟩
    obtain ⟨field,higgs⟩ := (complete_attachment a s Ω n I g x y).mp full
    obtain ⟨normal,key⟩ := c.mp ⟨packet,field⟩
    exact ⟨normal,higgs,key⟩
  · rintro ⟨normal,higgs,key⟩
    obtain ⟨packet,field⟩ := c.mpr ⟨normal,key⟩
    exact ⟨packet,(complete_attachment a s Ω n I g x y).mpr ⟨field,higgs⟩⟩

theorem full_original_implementer_exists_unique (law : LocalLaw.LocalLawParameters) (x y : Src) :
    (∃! g : Five, g ∈ SourceQualified.LiftFamily.implementingMaps (Packet law (FieldOf x))
        (Packet law (FieldOf y)) ∧ Act g x = y) ↔
      Normalize (FieldOf x) = Normalize (FieldOf y) ∧ x.higgs.value = y.higgs.value := by
  constructor
  · rintro ⟨g,proof,_⟩
    obtain ⟨normal,higgs,_⟩ := (lifted_implementer_iff a s Ω n I law g x y).mp proof
    exact ⟨normal,higgs⟩
  · rintro ⟨normal,higgs⟩
    exact ⟨_,(lifted_implementer_iff a s Ω n I law _ x y).mpr ⟨normal,higgs,rfl⟩,
      fun j hj => ((lifted_implementer_iff a s Ω n I law j x y).mp hj).2.2⟩

theorem common_physical_gauge_square (g : Five) (u : GlobalPhysicalGaugeFunction) (x : Src) :
    Act g (changeBosonicSource a s Ω n I u x) = changeBosonicSource a s Ω n I u (Act g x) := rfl

def atMark (v : NeutralSource a s Ω n I) (p : CoordinatePoint) (hp : p ∈ Ω)
    (A : FormedConnectionAt p) (H : FormedHiggsAt p) : Src := ⟨v,p,hp,A,H⟩

variable (law : LocalLaw.LocalLawParameters) (p : CoordinatePoint) (hp : p ∈ Ω)
  (A : FormedConnectionAt p) (H K : FormedHiggsAt p)
  (hvalue : H.value p = K.value p) (hjet : formedHiggsFirstJet p H = formedHiggsFirstJet p K)

include hvalue hjet in
/-- The registered scalar density and variation read precisely the point and first jet.
    The common polynomial retains its entire exterior-algebra sort. -/
theorem same_marked_original_answers (v : NeutralSource a s Ω n I) (q : Question Ω n I) :
    observe a s Ω n I law (atMark a s Ω n I v p hp A H) q =
      observe a s Ω n I law (atMark a s Ω n I v p hp A K) q := by
  have dens : sameEHHiggsDensity a s Ω n I law (atMark a s Ω n I v p hp A H) =
      sameEHHiggsDensity a s Ω n I law (atMark a s Ω n I v p hp A K) := by
    change fullHiggsDensity _ _ _ _ (H.value p) (formedHiggsFirstJet p H) =
      fullHiggsDensity _ _ _ _ (K.value p) (formedHiggsFirstJet p K)
    rw [hvalue,hjet]
    rfl
  cases q with
  | old _ | chargedPolynomial | fermionPolynomial | commonPolynomial | yangMillsComponents | fermionCurrent _ => rfl
  | higgsDensity => exact dens
  | bosonicDensity =>
    exact congrArg (fun d : ℝ => d + ∑ j, sameEHYangMillsDensities a s Ω n I law
      (atMark a s Ω n I v p hp A H) j) dens
  | higgsCurrent dir =>
    change fullHiggsCurrent _ _ dir (H.value p) (formedHiggsFirstJet p H) =
      fullHiggsCurrent _ _ dir (K.value p) (formedHiggsFirstJet p K)
    rw [hvalue,hjet]
    rfl

include hvalue hjet in
theorem same_marked_context (v : NeutralSource a s Ω n I) (q : CompleteQuestion Ω n I) :
    completeObserve a s Ω n I law (atMark a s Ω n I v p hp A H) q =
      completeObserve a s Ω n I law (atMark a s Ω n I v p hp A K) q := by
  induction q generalizing v with
  | original q => exact same_marked_original_answers a s Ω n I law p hp A H K hvalue hjet v q
  | domain op =>
    rw [actual_domain_question_is_computed_execution,actual_domain_question_is_computed_execution]
    rfl
  | after op q ih =>
    rw [actual_every_future_question_uses_actual_partial_step,actual_every_future_question_uses_actual_partial_step]
    change ((neutralExecute a s Ω n I op v).map _).map _ = ((neutralExecute a s Ω n I op v).map _).map _
    cases neutralExecute a s Ω n I op v with
    | none => rfl
    | some u => exact congrArg some (ih u)

include hvalue hjet in
theorem same_marked_history_answers (v : NeutralSource a s Ω n I) (w : List (SourceOperation Ω n))
    (q : CompleteQuestion Ω n I) :
    actualAnswers a s Ω n I law ⟨atMark a s Ω n I v p hp A H,w⟩ q =
      actualAnswers a s Ω n I law ⟨atMark a s Ω n I v p hp A K,w⟩ q := by
  simp only [actualAnswers,actual_run_is_original_run]
  change ((SSMOriginalReceivingNeutralHistories.neutralRun a s Ω n I w v).map _).map _ =
    ((SSMOriginalReceivingNeutralHistories.neutralRun a s Ω n I w v).map _).map _
  cases SSMOriginalReceivingNeutralHistories.neutralRun a s Ω n I w v with
  | none => rfl
  | some u => exact congrArg some (same_marked_context a s Ω n I law p hp A H K hvalue hjet u q)

def zeroHiggs : FormedHiggsAt (0 : CoordinatePoint) where
  value := fun _ _ => 0
  regular _ := differentiableAt_const _

/-- A smooth field with vanishing first jet at the mark and a nonzero value away from it. -/
def quadraticHiggs : FormedHiggsAt (0 : CoordinatePoint) where
  value := fun z _ => (z 0 : ℂ) * (z 0 : ℂ)
  regular _ := by
    have point : DifferentiableAt ℝ (fun z : CoordinatePoint => z (0 : Fin 4)) 0 := by fun_prop
    have c : DifferentiableAt ℝ (fun z : CoordinatePoint => (z 0 : ℂ)) 0 :=
      Complex.ofRealCLM.differentiableAt.comp (0 : CoordinatePoint) point
    exact c.mul c

theorem marked_Higgs_agreement :
    zeroHiggs.value 0 = quadraticHiggs.value 0 ∧
      formedHiggsFirstJet 0 zeroHiggs = formedHiggsFirstJet 0 quadraticHiggs := by
  constructor
  · funext k
    simp [zeroHiggs,quadraticHiggs]
  · let f : CoordinatePoint → ℂ := fun z => (z 0 : ℂ)
    have point : DifferentiableAt ℝ (fun z : CoordinatePoint => z (0 : Fin 4)) 0 := by fun_prop
    have diff : DifferentiableAt ℝ f 0 :=
      Complex.ofRealCLM.differentiableAt.comp (0 : CoordinatePoint) point
    have atZero : f 0 = 0 := by simp [f]
    have deriv : fderiv ℝ (fun z => f z * f z) 0 = 0 := by
      change fderiv ℝ (f * f) 0 = 0
      rw [(diff.hasFDerivAt.mul diff.hasFDerivAt).fderiv]
      apply ContinuousLinearMap.ext
      intro d
      simp [atZero,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
    funext mu i
    change fderiv ℝ (fun _ : CoordinatePoint => (0 : ℂ)) 0 _ =
      fderiv ℝ (fun z => f z * f z) 0 _
    simp [deriv]

theorem marked_Higgs_functions_differ : zeroHiggs.value ≠ quadraticHiggs.value := by
  intro h
  have read := congrFun (congrFun h (fun _ => (1 : ℝ))) (0 : Fin 2)
  norm_num [zeroHiggs,quadraticHiggs] at read

open AASC.SMOriginalSpatial145

/-- Both complete original preparations are licensed on their common metric. All registered
    finite-history answers coincide, while the actual retained functions exclude every full lift. -/
theorem licensed_histories_separate_attachment (z : EdgePhases I) (F : OriginalFamilyBasis I)
    (μ : {r : ℝ // 0 < r}) :
    let h := preparedHistory a s ⊤ 1 I z F μ 0 (by trivial) (occupiedConnectionAt 0) zeroHiggs
    let k := preparedHistory a s ⊤ 1 I z F μ 0 (by trivial) (occupiedConnectionAt 0) quadraticHiggs
    constructedLicensing (task a s ⊤ 1 I law) h (actualMetric a s ⊤ 1 I h) ∧
      constructedLicensing (task a s ⊤ 1 I law) k (actualMetric a s ⊤ 1 I h) ∧
      (∀ w q, actualAnswers a s ⊤ 1 I law (append a s ⊤ 1 I h w) q =
        actualAnswers a s ⊤ 1 I law (append a s ⊤ 1 I k w) q) ∧
      ∀ g : FiveUnitaryCoefficientGroup I,
        AASC.SMOriginalCurrentLicense165.changeSource a s ⊤ 1 I g h.original ≠ k.original := by
  dsimp only
  refine ⟨actual_prepared_current_law_is_canonically_licensed a s ⊤ 1 I law z F μ 0
      (by trivial) (occupiedConnectionAt 0) zeroHiggs,
    actual_prepared_current_law_is_canonically_licensed a s ⊤ 1 I law z F μ 0
      (by trivial) (occupiedConnectionAt 0) quadraticHiggs, ?_, ?_⟩
  · intro w q
    exact same_marked_history_answers a s ⊤ 1 I law 0 (by trivial) (occupiedConnectionAt 0)
      zeroHiggs quadraticHiggs marked_Higgs_agreement.1 marked_Higgs_agreement.2
      (preparedNeutralSource a s ⊤ 1 I z F μ) w q
  · intro g eq
    exact marked_Higgs_functions_differ ((complete_attachment a s ⊤ 1 I g _ _).mp eq).2

end AASC.SMOriginalMarkedHiggs166

namespace AASC.SMOriginalNeutralBoundary166

open AASCKleinGordon AASCSemanticExhaustion TopologicalSpace
open AASCMetricConstruction AASCMetricityOriginalAssembly AASC.KernelReference
open AASCKleinGordon.StructuralSM AASCKleinGordon.StructuralSM.GenerationPacket
open AASCKleinGordon.StructuralSM.RetainedSource AASCKleinGordon.StructuralSM.GradedGauge
open AASCKleinGordon.StructuralSM.SourceQualified.Stabilizer
open AASCKleinGordon.StructuralSM.SourceQualified.FamilyReflection
open AASCKleinGordon.StructuralSM.CustodialFamilyReception
open AASCKleinGordon.StructuralSM.BosonicJet AASCKleinGordon.StructuralSM.CommonBosonicDensity
open AASCKleinGordon.StructuralSM.PhysicalOperative
open AASCKleinGordon.StructuralSM.RetainedSource.GaugeFactorCommutant

variable {J : Type} [Fintype J] [DecidableEq J]

/-- Compose the two original endpoint projections with the original propagation
    and its adjoint, then use the registered trace operation. -/
def transferUse (L E : ℝ) (i j : J) : OriginalFamilyUse J :=
  .trace (.compose
    (.compose
      (.compose (.generator (.leptonProjection (leptonEndpointEquiv j)))
        (.generator (.propagation L E)))
      (.generator (.leptonProjection (leptonEndpointEquiv i))))
    (.adjoint (.generator (.propagation L E))))

private theorem transfer_unbased (z : EdgePhases J) (pars : OriginalFamilyParameters)
    (L E : ℝ) (i j : J) :
    evalOriginalFamilyUse z pars (transferUse L E i j) =
      if 0 < E then .ok (.scalar (neutralTransferProbability (boundaryTime pars.massScale L E) i j : ℂ))
      else .error .parameterDomain := by
  by_cases energy : 0 < E
  · rw [if_pos energy]
    calc
      _ = .ok (.scalar (((leptonEndpointEquiv j).projector * neutralFlow (boundaryTime pars.massScale L E) *
          (leptonEndpointEquiv i).projector * star (neutralFlow (boundaryTime pars.massScale L E))).trace)) := by
        simp [transferUse, evalOriginalFamilyUse, originalUseFamily, originalGeneratorFamily,
          evalFamilyUse, evalFamilyGenerator, pars.massScale_pos, energy, adjointFamilyValue,
          composeFamilyValues, traceFamilyValue]
      _ = _ := congrArg (fun c : ℂ => (Except.ok (FamilyValue.scalar c) : FamilyResult J))
        (neutralTransferProbability_readout (boundaryTime pars.massScale L E) i j)
  · simp [transferUse, evalOriginalFamilyUse, originalUseFamily, originalGeneratorFamily,
      evalFamilyUse, evalFamilyGenerator, energy]

variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)
  (I : Type) [Fintype I] [DecidableEq I]

local notation "Src" => SSMOriginalCurrentLawSource.Source a s Ω n I
local notation "Hist" => SSMOriginalCurrentLawSource.History a s Ω n I
local notation "Read" => SSMOriginalCurrentLawQuestions.observe a s Ω n I
local notation "Ans" => SSMOriginalCurrentLawQuestions.answers a s Ω n I
local notation "Run" => SSMOriginalCurrentLawSource.run a s Ω n I
local notation "Packet" => actualNeutralCoefficientPacket a s Ω n I

/-- Equality of the two actual registered outputs is a complete test of equality
    of the original four-matrix packet on the attained endpoint image. -/
theorem two_registered_readers_iff_packet (law : LocalLaw.LocalLawParameters) (x y : Src) :
    (Read law x .chargedPolynomial = Read law y .chargedPolynomial ∧
      Read law x (.old (.original .weinberg)) = Read law y (.old (.original .weinberg))) ↔
    Packet law x.original = Packet law y.original := by
  constructor
  · rintro ⟨polynomial,neutral⟩
    have charged : representedChargedParameters a s Ω n I x.original =
        representedChargedParameters a s Ω n I y.original :=
      (SSMOriginalCurrentLawQuestions.actual_charged_reader_recovers_current_coefficients
        a s Ω n I law x).symm.trans ((congrArg (physicalDiracCoefficients I) polynomial).trans
        (SSMOriginalCurrentLawQuestions.actual_charged_reader_recovers_current_coefficients
          a s Ω n I law y))
    apply ChargedNeutralPacket.ext
    · change Flavor.YukawaPair.mk _ _ = Flavor.YukawaPair.mk _ _
      congr 1
      · exact congrArg ChargedSM.YukawaParameters.up charged
      · exact congrArg ChargedSM.YukawaParameters.down charged
    · apply Subtype.ext
      apply MajoranaPair.ext
      · exact congrArg ChargedSM.YukawaParameters.chargedLepton charged
      · exact neutral
  · intro packet
    have charged := dirac_yukawa_parameters_ext I (representedChargedParameters a s Ω n I x.original)
      (representedChargedParameters a s Ω n I y.original)
      (congrArg (fun t : ChargedNeutralPacket I => t.quark.up) packet)
      (congrArg (fun t : ChargedNeutralPacket I => t.quark.down) packet)
      (congrArg (fun t : ChargedNeutralPacket I => t.lepton.val.charged) packet)
    exact ⟨congrArg (physicalChargedLaw I) charged,
      congrArg (fun t : ChargedNeutralPacket I => t.lepton.val.neutral) packet⟩

/-- Within the original memory, apparatus and positive mass cohort the two
    measured fields characterize equality of *all* original neutral future
    contexts, including failures of registered family expressions. -/
theorem two_registered_readers_iff_neutral_contexts (law : LocalLaw.LocalLawParameters)
    (g : FiveUnitaryCoefficientGroup I) (x y : Src)
    (native : x.original.native = y.original.native) (old : x.original.old = y.original.old)
    (mass : x.original.massScale = y.original.massScale) :
    let z := AASC.SMOriginalCurrentLicense165.changeSource a s Ω n I g x
    (Read law z .chargedPolynomial = Read law y .chargedPolynomial ∧
      Read law z (.old (.original .weinberg)) = Read law y (.old (.original .weinberg))) ↔
    ∀ q, Read law z (.old q) = Read law y (.old q) := by
  intro z
  rw [two_registered_readers_iff_packet]
  constructor
  · intro same
    have arrow : g • Packet law x.original = Packet law y.original :=
      (actual_neutral_packet_basis_square a s Ω n I law g x.original).symm.trans same
    apply actual_four_coefficient_arrows_lift_fixed_original_ledger a s Ω n I
      law x.original y.original g native old mass
    · exact congrArg (fun t : ChargedNeutralPacket I => t.quark.up) arrow
    · exact congrArg (fun t : ChargedNeutralPacket I => t.quark.down) arrow
    · exact congrArg (fun t : ChargedNeutralPacket I => t.lepton.val.charged) arrow
    · exact congrArg (fun t : ChargedNeutralPacket I => t.lepton.val.neutral) arrow
  · intro allRead
    apply actual_neutral_receiver_equality_reflects_coefficient_packet
    apply (ContextualQuotient.classify_eq_iff _ _ _).mpr
    exact allRead

/-- The actual registered family question returns the same real transfer scalar
    in every stored basis and preserves its original parameter-domain rejection. -/
theorem registered_transfer (law : LocalLaw.LocalLawParameters) (x : Src) (L E : ℝ) (i j : I) :
    Read law x (.old (.original (.family (transferUse L E i j)))) =
      if 0 < E then .ok (.scalar (neutralTransferProbability (boundaryTime x.original.massScale.val L E) i j : ℂ))
      else .error .parameterDomain := by
  change evalOriginalFamilyUseInBasis x.original.phases
    (fixedFamilyParameters a s Ω n I law x.original) x.original.basis.familyBasis (transferUse L E i j) = _
  rw [original_family_coordinate_covariance, transfer_unbased]
  by_cases energy : 0 < E
  · simp only [if_pos energy, reexpressFamilyResult, reexpressFamilyValue, fixedFamilyParameters]
  · simp only [if_neg energy, reexpressFamilyResult]

/-- A failed history has no answer. On a successful history the family reader
    reports the original failure tag at nonpositive energy. -/
theorem partial_transfer_answer (law : LocalLaw.LocalLawParameters) (h : Hist) (L E : ℝ) (i j : I) :
    Ans law h (.original (.old (.original (.family (transferUse L E i j))))) =
      (Run h.program h.original).map (fun x =>
        if 0 < E then .ok (.scalar (neutralTransferProbability (boundaryTime x.original.massScale.val L E) i j : ℂ))
        else .error .parameterDomain) := by
  rw [SSMOriginalCurrentLawQuestions.actual_question_response_is_partial_endpoint]
  cases Run h.program h.original with
  | none => rfl
  | some y => exact congrArg some (registered_transfer a s Ω n I law y L E i j)

/-- The same canonically licensed metric endpoint yields the complete charged
    decoder, linked Weinberg tensor and neutral mass with the same Higgs vacuum.
    A single positive length works for all distinct intrinsic charged-lepton
    endpoints in the registered family boundary question at the supplied energy. -/
theorem licensed_measured_neutral_boundary (law : LocalLaw.LocalLawParameters)
    (h : Hist) (metric : Option MetricField)
    (lic : constructedLicensing (SSMOriginalCurrentLawCanonical.task a s Ω n I law) h metric)
    (E : ℝ) (energy : 0 < E) :
    ∃ (y : Src) (L : ℝ), Run h.program h.original = some y ∧
      metric = some (currentMetric a s Ω n I (neutralToRaw a s Ω n I y.original)) ∧ 0 < L ∧
      (Ans law h (.original .chargedPolynomial)).map (physicalDiracCoefficients I) =
        some (representedChargedParameters a s Ω n I y.original) ∧
      Ans law h (.original (.old (.original .weinberg))) =
        some (sourceWeinberg a s Ω n I law y.original) ∧
      Ans law h (.original (.old (.original .mass))) =
        some ((((law.higgsV : ℂ)^2)/2) • sourceWeinberg a s Ω n I law y.original) ∧
      Ans law h (.original (.old (.original (.propagation L E)))) =
        some (some (sourceNeutralFlow a s Ω n I y.original L E)) ∧
      ∀ i j : I, i ≠ j →
        0 < neutralTransferProbability (boundaryTime y.original.massScale.val L E) i j ∧
        Ans law h (.original (.old (.original (.family (transferUse L E i j))))) =
          some (.ok (.scalar (neutralTransferProbability (boundaryTime y.original.massScale.val L E) i j : ℂ))) := by
  obtain ⟨y,run,licensedMetric⟩ := SSMOriginalCurrentLawCanonical.licensed_current_law_metric_has_actual_endpoint
    a s Ω n I law h metric lic
  obtain ⟨L,length,positive⟩ := neutralBoundary_positive_transfer (I := I)
    y.original.massScale.val E y.original.massScale.property energy
  have reply (q : SSMOriginalCurrentLawQuestions.Question Ω n I) :
      Ans law h (.original q) = some (Read law y q) := by
    simp only [SSMOriginalCurrentLawQuestions.actual_question_response_is_partial_endpoint,run,Option.map_some]
  refine ⟨y,L,run,licensedMetric,length,?_,reply _,?_,?_,?_⟩
  · exact (SSMOriginalCurrentLawQuestions.actual_charged_coefficient_recovery_after_every_partial_program
      a s Ω n I law h).trans (by rw [run,Option.map_some])
  · exact (reply _).trans (congrArg some (actual_same_higgs_neutral_mass_receipt a s Ω n I law y.original).symm)
  · rw [reply]
    change some (if 0 < E then some (sourceNeutralFlow a s Ω n I y.original L E) else none) = _
    rw [if_pos energy]
  · intro i j hij
    exact ⟨positive i j hij,(reply _).trans
      (congrArg some ((registered_transfer a s Ω n I law y L E i j).trans (if_pos energy)))⟩

/-- A concrete pair of distinct family labels on an original prepared history.
    At energy one the registered question returns a strictly positive scalar. -/
theorem prepared_three_label_transfer (law : LocalLaw.LocalLawParameters)
    (z : EdgePhases (Fin 3)) (F : OriginalFamilyBasis (Fin 3)) (μ : {r : ℝ // 0 < r})
    (point : CoordinatePoint) (inDomain : point ∈ Ω)
    (connection : FormedConnectionAt point) (higgs : FormedHiggsAt point) :
    let h := SSMOriginalCurrentLawCanonical.preparedHistory a s Ω n (Fin 3)
      z F μ point inDomain connection higgs
    constructedLicensing (SSMOriginalCurrentLawCanonical.task a s Ω n (Fin 3) law) h
      (SSMOriginalCurrentLawCanonical.actualMetric a s Ω n (Fin 3) h) ∧
    ∃ L : ℝ, 0 < L ∧ 0 < neutralTransferProbability (boundaryTime μ.val L 1) (0 : Fin 3) 1 ∧
      SSMOriginalCurrentLawQuestions.answers a s Ω n (Fin 3) law h
        (.original (.old (.original (.family (transferUse L 1 (0 : Fin 3) 1))))) =
        some (.ok (.scalar (neutralTransferProbability (boundaryTime μ.val L 1) (0 : Fin 3) 1 : ℂ))) := by
  intro h
  obtain ⟨L,length,positive⟩ := neutralBoundary_positive_transfer (I := Fin 3)
    μ.val 1 μ.property zero_lt_one
  refine ⟨SSMOriginalCurrentLawCanonical.actual_prepared_current_law_is_canonically_licensed
    a s Ω n (Fin 3) law z F μ point inDomain connection higgs,L,length,positive 0 1 (by decide),?_⟩
  have answer := registered_transfer a s Ω n (Fin 3) law h.original L 1 (0 : Fin 3) 1
  exact congrArg some (answer.trans (if_pos (show (0 : ℝ) < 1 from zero_lt_one)))

end AASC.SMOriginalNeutralBoundary166

#check AASC.SMOriginalDeclarationEdge166.deformationEndpoints
#print axioms AASC.SMOriginalDeclarationEdge166.deformationEndpoints
#check AASC.SMOriginalDeclarationEdge166.deformation_endpoints_readback
#print axioms AASC.SMOriginalDeclarationEdge166.deformation_endpoints_readback
#check AASC.SMOriginalDeclarationEdge166.readEndpoint
#print axioms AASC.SMOriginalDeclarationEdge166.readEndpoint
#check AASC.SMOriginalDeclarationEdge166.atCut
#print axioms AASC.SMOriginalDeclarationEdge166.atCut
#check AASC.SMOriginalDeclarationEdge166.responseFromEndpoint
#print axioms AASC.SMOriginalDeclarationEdge166.responseFromEndpoint
#check AASC.SMOriginalDeclarationEdge166.parent_endpoint_excluded_on_proper_cut
#print axioms AASC.SMOriginalDeclarationEdge166.parent_endpoint_excluded_on_proper_cut
#check AASC.SMOriginalDeclarationEdge166.omitTwoRoles
#print axioms AASC.SMOriginalDeclarationEdge166.omitTwoRoles
#check AASC.SMOriginalDeclarationEdge166.includeFeature
#print axioms AASC.SMOriginalDeclarationEdge166.includeFeature
#check AASC.SMOriginalDeclarationEdge166.restrictedInventory
#print axioms AASC.SMOriginalDeclarationEdge166.restrictedInventory
#check AASC.SMOriginalDeclarationEdge166.restricted_native_modules
#print axioms AASC.SMOriginalDeclarationEdge166.restricted_native_modules
#check AASC.SMOriginalDeclarationEdge166.retain_product_coverage
#print axioms AASC.SMOriginalDeclarationEdge166.retain_product_coverage
#check AASC.SMOriginalDeclarationEdge166.restricted_endpoint_codes_empty
#print axioms AASC.SMOriginalDeclarationEdge166.restricted_endpoint_codes_empty
#check AASC.SMOriginalDeclarationEdge166.coverage_does_not_force_endpoint_issue
#print axioms AASC.SMOriginalDeclarationEdge166.coverage_does_not_force_endpoint_issue
#check AASC.SMOriginalMarkedHiggs166.reattach
#print axioms AASC.SMOriginalMarkedHiggs166.reattach
#check AASC.SMOriginalMarkedHiggs166.reattach_original
#print axioms AASC.SMOriginalMarkedHiggs166.reattach_original
#check AASC.SMOriginalMarkedHiggs166.complete_attachment
#print axioms AASC.SMOriginalMarkedHiggs166.complete_attachment
#check AASC.SMOriginalMarkedHiggs166.lifted_implementer_iff
#print axioms AASC.SMOriginalMarkedHiggs166.lifted_implementer_iff
#check AASC.SMOriginalMarkedHiggs166.full_original_implementer_exists_unique
#print axioms AASC.SMOriginalMarkedHiggs166.full_original_implementer_exists_unique
#check AASC.SMOriginalMarkedHiggs166.common_physical_gauge_square
#print axioms AASC.SMOriginalMarkedHiggs166.common_physical_gauge_square
#check AASC.SMOriginalMarkedHiggs166.atMark
#print axioms AASC.SMOriginalMarkedHiggs166.atMark
#check AASC.SMOriginalMarkedHiggs166.same_marked_original_answers
#print axioms AASC.SMOriginalMarkedHiggs166.same_marked_original_answers
#check AASC.SMOriginalMarkedHiggs166.same_marked_context
#print axioms AASC.SMOriginalMarkedHiggs166.same_marked_context
#check AASC.SMOriginalMarkedHiggs166.same_marked_history_answers
#print axioms AASC.SMOriginalMarkedHiggs166.same_marked_history_answers
#check AASC.SMOriginalMarkedHiggs166.zeroHiggs
#print axioms AASC.SMOriginalMarkedHiggs166.zeroHiggs
#check AASC.SMOriginalMarkedHiggs166.quadraticHiggs
#print axioms AASC.SMOriginalMarkedHiggs166.quadraticHiggs
#check AASC.SMOriginalMarkedHiggs166.marked_Higgs_agreement
#print axioms AASC.SMOriginalMarkedHiggs166.marked_Higgs_agreement
#check AASC.SMOriginalMarkedHiggs166.marked_Higgs_functions_differ
#print axioms AASC.SMOriginalMarkedHiggs166.marked_Higgs_functions_differ
#check AASC.SMOriginalMarkedHiggs166.licensed_histories_separate_attachment
#print axioms AASC.SMOriginalMarkedHiggs166.licensed_histories_separate_attachment
#check AASC.SMOriginalNeutralBoundary166.transferUse
#print axioms AASC.SMOriginalNeutralBoundary166.transferUse
#check AASC.SMOriginalNeutralBoundary166.two_registered_readers_iff_packet
#print axioms AASC.SMOriginalNeutralBoundary166.two_registered_readers_iff_packet
#check AASC.SMOriginalNeutralBoundary166.two_registered_readers_iff_neutral_contexts
#print axioms AASC.SMOriginalNeutralBoundary166.two_registered_readers_iff_neutral_contexts
#check AASC.SMOriginalNeutralBoundary166.registered_transfer
#print axioms AASC.SMOriginalNeutralBoundary166.registered_transfer
#check AASC.SMOriginalNeutralBoundary166.partial_transfer_answer
#print axioms AASC.SMOriginalNeutralBoundary166.partial_transfer_answer
#check AASC.SMOriginalNeutralBoundary166.licensed_measured_neutral_boundary
#print axioms AASC.SMOriginalNeutralBoundary166.licensed_measured_neutral_boundary
#check AASC.SMOriginalNeutralBoundary166.prepared_three_label_transfer
#print axioms AASC.SMOriginalNeutralBoundary166.prepared_three_label_transfer
