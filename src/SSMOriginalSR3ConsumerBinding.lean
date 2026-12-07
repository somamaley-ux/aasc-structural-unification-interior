import SSMOriginalSR3Presentation

/-!
Three original SR3 consumer slots on the fixed 706 source image. The carrier
clause preserves the original whole profile along the supplied admissible
alpha relation (PSM3 Definitions 4.1--4.3, Theorem 5.2; SR3 section 8.1).
It neither populates alpha nor turns a carrier descriptor into an invocation.
The other twelve SR3 slots and all SR2 predicates are unchanged symbolic
inputs, not certified original source bindings or inferred qualifications.
-/
namespace AASC.SMOriginalSR3ConsumerBinding
open AASC.SMA5 AASC.SMA6 AASC.SMPreparedSource AASC.SMChargeAttachment
  AASC.SMA4Origin AASC.SMA4Retention AASC.SMOriginalAlgebraImage
  AASC.SMNativeA6Incidence AASC.SMWholeSourceReader AASC.SMContextAlgebraicReader
  AASC.SMOriginalSR3CarrierIncidence AASC.SMOriginalSR3SourceExtraction
  AASC.SMOriginalSR3OperationObservation AASC.SMOriginalSR3NativeObservation
  AASC.SMOriginalSR3ActionQualification AASC.SMOriginalFullSR3Source
  AASC.SMOriginalSubcarrierQualification AASC.SMOriginalSR3Comparison
  AASC.SMOriginalSR3Presentation
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {I : Type} {D : I} {y : OriginalYD I D}
  {k : OriginalParticleInputs y} {R : ResponseGraphs k}
  (source : OriginalObservedCore (R := R))
  (g : SourceContext source.algebra.carriers)
  {Z : Type}
  {C : AbelianRefinement (SourceChargeSite (originalProtocol source) (originalAlgRef source) g)}
  {F : OriginalResidualCarriers (sourcePreparation g) Z}
  {full : OriginalFullV (sourcePreparation g) Z F}
  (base : OriginalSourceInventory (originalProtocol source) (originalAlgRef source) g
    (C := C) (full := full))
  (family : OriginalP3SubcarrierFamily source base.arguments)
  (incident : JoinedProductIncidence source g base family)
  (original : OriginalCarrierWitnesses source)

local notation "m1" => sourceModules (featureAttachmentSource source g base family incident)

def fixedNativeKcarrier (a : source.algebra.carriers.AlgebraIndex) : Prop :=
  ∀ site e v, source.algebra.carriers.alpha a site e v →
    originalSourceCarrierProfile source original site e =
      originalAlgebraicCarrierProfile source original a site v

theorem original_carrier_law_binds_whole_profile (a : source.algebra.carriers.AlgebraIndex) :
    fixedNativeKcarrier source original a := by
  intro site e v alpha
  exact original_alpha_preserves_whole_carrier_profile source original a site e v alpha

section FixedImage
variable (sector : base.earlier.SectorLedger) (product : base.earlier.ProductStatus sector)
  (coupled : base.earlier.CoupledLedger sector)
  (algebra : {a : source.algebra.carriers.AlgebraIndex // base.earlier.algebraQualified a})
  (chargeReady : base.earlier.chargeQualified C) (baseline : base.earlier.DefBase)

local notation "candidate" => nativeCandidate source g base family incident
  sector product coupled algebra chargeReady baseline

def sourceImageKcarrier (representation : RepresentationData m1) : Prop :=
  representation = candidate ∧ fixedNativeKcarrier source original algebra.val

theorem carrier_clause_holds_on_actual_source_image :
    sourceImageKcarrier source g base family incident original
      sector product coupled algebra chargeReady baseline candidate :=
  ⟨rfl, original_carrier_law_binds_whole_profile source original algebra.val⟩

/-- Install the proved formulas in the actual consumer. No truth or source
meaning is inferred for the symbolic fallback's twelve SR3 or eleven SR2 slots.
This is an explicitly fixed-image restriction, not a new global S3 definition.
-/
def bindOriginalConsumer (q : OriginalQualifications m1) : OriginalQualifications m1 where
  SR2 := q.SR2
  SR3 := fun clause representation => match clause with
    | .carrier => sourceImageKcarrier source g base family incident original
        sector product coupled algebra chargeReady baseline representation
    | .action => sourceImageKact source g base family incident
        sector product coupled algebra chargeReady baseline representation
    | .subcarrier => sourceImageKsub source g base family incident
        sector product coupled algebra chargeReady baseline original representation
    | other => q.SR3 other representation


theorem consumer_keeps_original_SR2
    (q : OriginalQualifications (sourceModules
      (featureAttachmentSource source g base family incident))) :
    (bindOriginalConsumer source g base family incident original
      sector product coupled algebra chargeReady baseline q).SR2 = q.SR2 := rfl

theorem consumer_carrier_is_source_formula
    (q : OriginalQualifications (sourceModules
      (featureAttachmentSource source g base family incident))) (representation : RepresentationData m1) :
    (bindOriginalConsumer source g base family incident original
      sector product coupled algebra chargeReady baseline q).SR3 .carrier representation =
    sourceImageKcarrier source g base family incident original
      sector product coupled algebra chargeReady baseline representation := rfl

theorem consumer_action_is_source_formula
    (q : OriginalQualifications (sourceModules
      (featureAttachmentSource source g base family incident))) (representation : RepresentationData m1) :
    (bindOriginalConsumer source g base family incident original
      sector product coupled algebra chargeReady baseline q).SR3 .action representation =
    sourceImageKact source g base family incident
      sector product coupled algebra chargeReady baseline representation := rfl

theorem consumer_subcarrier_is_source_formula
    (q : OriginalQualifications (sourceModules
      (featureAttachmentSource source g base family incident))) (representation : RepresentationData m1) :
    (bindOriginalConsumer source g base family incident original
      sector product coupled algebra chargeReady baseline q).SR3 .subcarrier representation =
    sourceImageKsub source g base family incident
      sector product coupled algebra chargeReady baseline original representation := rfl

theorem consumer_keeps_other_clauses
    (q : OriginalQualifications (sourceModules
      (featureAttachmentSource source g base family incident))) (clause : OtherSR3Clause)
    (notCarrier : clause ≠ .carrier) (notAction : clause ≠ .action)
    (notSubcarrier : clause ≠ .subcarrier) (representation : RepresentationData m1) :
    (bindOriginalConsumer source g base family incident original
      sector product coupled algebra chargeReady baseline q).SR3 clause representation =
      q.SR3 clause representation := by
  cases clause <;> simp_all [bindOriginalConsumer]

/-- Three slots hold by original source laws. This is not full qualification. -/
theorem actual_candidate_satisfies_three_bound_clauses
    (q : OriginalQualifications (sourceModules
      (featureAttachmentSource source g base family incident)))
    (p3 : OriginalP3SubcarrierQualified source original family) :
    (bindOriginalConsumer source g base family incident original
      sector product coupled algebra chargeReady baseline q).SR3 .carrier candidate ∧
    (bindOriginalConsumer source g base family incident original
      sector product coupled algebra chargeReady baseline q).SR3 .action candidate ∧
    (bindOriginalConsumer source g base family incident original
      sector product coupled algebra chargeReady baseline q).SR3 .subcarrier candidate :=
  ⟨carrier_clause_holds_on_actual_source_image source g base family incident original
      sector product coupled algebra chargeReady baseline,
    action_clause_holds_on_actual_source_image source g base family incident
      sector product coupled algebra chargeReady baseline,
    subcarrier_clause_holds_on_actual_source_image source g base family incident
      sector product coupled algebra chargeReady baseline original p3⟩


theorem consumer_point_is_actual_source_candidate
    (q : OriginalQualifications (sourceModules
      (featureAttachmentSource source g base family incident)))
    (point : RepresentationPoint (sourceModules
      (featureAttachmentSource source g base family incident))
      (bindOriginalConsumer source g base family incident original
        sector product coupled algebra chargeReady baseline q)) : representationData point = candidate := by
  exact (point.originalOtherClauses .carrier).1

/-- The parent identity follows from the real consumer clause; it is not an
additional matching field, nor a constructor for an inhabited survivor. -/
theorem consumer_parent_is_original_product
    (q : OriginalQualifications (sourceModules
      (featureAttachmentSource source g base family incident)))
    (point : RepresentationPoint (sourceModules
      (featureAttachmentSource source g base family incident))
      (bindOriginalConsumer source g base family incident original
        sector product coupled algebra chargeReady baseline q)) :
    point.parent.val = nativeProduct source g base family incident
      (sourceProductData source g base family incident
        sector product coupled algebra chargeReady baseline) := by
  exact congrArg (fun representation : RepresentationData m1 => representation.parentProduct)
    (consumer_point_is_actual_source_candidate source g base family incident original
      sector product coupled algebra chargeReady baseline q point)

theorem consumer_point_preserves_original_profiles
    (q : OriginalQualifications (sourceModules
      (featureAttachmentSource source g base family incident)))
    (point : RepresentationPoint (sourceModules
      (featureAttachmentSource source g base family incident))
      (bindOriginalConsumer source g base family incident original
        sector product coupled algebra chargeReady baseline q))
    (site : SourceSite (programme (originalProtocol source)))
    (e : R.E site.val.1 site.val.2) (v : source.algebra.carriers.V algebra.val site)
    (alpha : source.algebra.carriers.alpha algebra.val site e v) :
    originalSourceCarrierProfile source original site e =
      originalAlgebraicCarrierProfile source original algebra.val site v := by
  exact (point.originalOtherClauses .carrier).2 site e v alpha

end FixedImage
end AASC.SMOriginalSR3ConsumerBinding
