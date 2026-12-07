import SSMOriginalSR3Comparison

/-!
Fixed-source SR3 presentation comparison for the actual 704 source and the
705 feature-receipt presentation. No arbitrary cross-program comparison,
global role-carrier equivalence, source standing, or fresh qualification is
received or manufactured. All maps below are computed on these two sources.
Kact and Ksub are bound to their original formulas on the actual computed
source image. The other thirteen source predicates remain separate duties.
-/
namespace AASC.SMOriginalSR3Presentation
open AASC.SMA5 AASC.SMA6 AASC.SMPreparedSource AASC.SMChargeAttachment
  AASC.SMA4Origin AASC.SMA4Retention AASC.SMOriginalAlgebraImage
  AASC.SMNativeA6Incidence AASC.SMWholeSourceReader AASC.SMContextAlgebraicReader
  AASC.SMOriginalSR3CarrierIncidence AASC.SMOriginalSR3SourceExtraction
  AASC.SMOriginalSR3OperationObservation AASC.SMOriginalSR3NativeObservation
  AASC.SMOriginalSR3ActionQualification AASC.SMOriginalFullSR3Source
  AASC.SMOriginalSubcarrierQualification AASC.SMOriginalSR3Comparison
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

local notation "s0" => joinedNativeFullSource source g base family incident
local notation "s1" => featureAttachmentSource source g base family incident
local notation "m0" => sourceModules s0
local notation "m1" => sourceModules s1

def OriginalRoleReceipt (sector : base.earlier.SectorLedger)
    (product : base.earlier.ProductStatus sector) (coupled : base.earlier.CoupledLedger sector)
    (a : source.algebra.carriers.AlgebraIndex)
    (feature : Feature (originalProtocol source) (originalAlgRef source) a g
      (joinedDeclarations source g base family a)) : Type :=
  Σ role : base.earlier.ProductRole sector product coupled,
    incident sector product coupled a feature role

def NativeRoleReceipt (sector : base.earlier.SectorLedger)
    (product : base.earlier.ProductStatus sector) (coupled : base.earlier.CoupledLedger sector)
    (a : source.algebra.carriers.AlgebraIndex)
    (feature : Feature (originalProtocol source) (originalAlgRef source) a g
      (joinedDeclarations source g base family a)) : Type :=
  Σ attachment : OriginalFeatureAttachment source g base family incident sector product coupled,
    PLift (featureAttachmentAddress source g base family incident attachment = ⟨a, feature⟩)

section ReceiptFibre
variable (sector : base.earlier.SectorLedger) (product : base.earlier.ProductStatus sector)
  (coupled : base.earlier.CoupledLedger sector) (a : source.algebra.carriers.AlgebraIndex)
  (feature : Feature (originalProtocol source) (originalAlgRef source) a g
    (joinedDeclarations source g base family a))

def toNativeReceipt
    (receipt : OriginalRoleReceipt source g base family incident sector product coupled a feature) :
    NativeRoleReceipt source g base family incident sector product coupled a feature :=
  ⟨⟨a, feature, receipt.1, receipt.2⟩, ⟨rfl⟩⟩

def toOriginalReceipt
    (receipt : NativeRoleReceipt source g base family incident sector product coupled a feature) :
    OriginalRoleReceipt source g base family incident sector product coupled a feature := by
  rcases receipt with ⟨⟨j, oldFeature, role, witness⟩, same⟩
  have sameAddress := same.down
  change (⟨j, oldFeature⟩ : Σ a : source.algebra.carriers.AlgebraIndex,
    Feature (originalProtocol source) (originalAlgRef source) a g
      (joinedDeclarations source g base family a)) = ⟨a, feature⟩ at sameAddress
  cases sameAddress
  exact ⟨role, witness⟩

theorem original_receipt_roundtrip
    (receipt : OriginalRoleReceipt source g base family incident sector product coupled a feature) :
    toOriginalReceipt source g base family incident sector product coupled a feature
      (toNativeReceipt source g base family incident sector product coupled a feature receipt) = receipt := by
  rcases receipt with ⟨role, witness⟩
  rfl

theorem native_receipt_roundtrip
    (receipt : NativeRoleReceipt source g base family incident sector product coupled a feature) :
    toNativeReceipt source g base family incident sector product coupled a feature
      (toOriginalReceipt source g base family incident sector product coupled a feature receipt) = receipt := by
  rcases receipt with ⟨⟨j, oldFeature, role, witness⟩, same⟩
  have sameAddress := same.down
  change (⟨j, oldFeature⟩ : Σ a : source.algebra.carriers.AlgebraIndex,
    Feature (originalProtocol source) (originalAlgRef source) a g
      (joinedDeclarations source g base family a)) = ⟨a, feature⟩ at sameAddress
  cases sameAddress
  rfl

def receiptEquiv :
    OriginalRoleReceipt source g base family incident sector product coupled a feature ≃
      NativeRoleReceipt source g base family incident sector product coupled a feature where
  toFun := toNativeReceipt source g base family incident sector product coupled a feature
  invFun := toOriginalReceipt source g base family incident sector product coupled a feature
  left_inv := original_receipt_roundtrip source g base family incident sector product coupled a feature
  right_inv := native_receipt_roundtrip source g base family incident sector product coupled a feature

theorem receipt_equiv_keeps_original_role
    (receipt : OriginalRoleReceipt source g base family incident sector product coupled a feature) :
    ((receiptEquiv source g base family incident sector product coupled a feature receipt).1).originalRole =
      receipt.1 := rfl

theorem receipt_equiv_keeps_type_valued_witness
    (receipt : OriginalRoleReceipt source g base family incident sector product coupled a feature) :
    ((receiptEquiv source g base family incident sector product coupled a feature receipt).1).receipt =
      receipt.2 := rfl
end ReceiptFibre

def originalOccurrence (a : source.algebra.carriers.AlgebraIndex)
    (feature : Feature (originalProtocol source) (originalAlgRef source) a g
      (joinedDeclarations source g base family a))
    (occurrence : FeatureOccurrence (s := s1) feature) :
    FeatureOccurrence (s := s0) feature := by
  cases feature <;> exact occurrence

def originalOperand (a : source.algebra.carriers.AlgebraIndex)
    (feature : Feature (originalProtocol source) (originalAlgRef source) a g
      (joinedDeclarations source g base family a))
    (occurrence : FeatureOccurrence (s := s1) feature)
    (operand : SubjectIndex (s := s1) feature occurrence) :
    SubjectIndex (s := s0) feature
      (originalOccurrence source g base family incident a feature occurrence) := by
  cases feature <;> exact operand

def originalSubject {a : source.algebra.carriers.AlgebraIndex} (subject : Subject s1 a) :
    Subject s0 a where
  feature := subject.feature
  occurrence := originalOccurrence source g base family incident a subject.feature subject.occurrence
  operand := originalOperand source g base family incident a
    subject.feature subject.occurrence subject.operand

theorem original_subject_roundtrip {a : source.algebra.carriers.AlgebraIndex}
    (subject : Subject s0 a) :
    originalSubject source g base family incident
      (featureNativeSubject source g base family incident subject) = subject := by
  rcases subject with ⟨feature, occurrence, operand⟩
  cases feature <;> rfl

theorem native_subject_roundtrip {a : source.algebra.carriers.AlgebraIndex}
    (subject : Subject s1 a) :
    featureNativeSubject source g base family incident
      (originalSubject source g base family incident subject) = subject := by
  rcases subject with ⟨feature, occurrence, operand⟩
  cases feature <;> rfl

def subjectEquiv (a : source.algebra.carriers.AlgebraIndex) : Subject s0 a ≃ Subject s1 a where
  toFun := featureNativeSubject source g base family incident
  invFun := originalSubject source g base family incident
  left_inv := original_subject_roundtrip source g base family incident
  right_inv := native_subject_roundtrip source g base family incident

theorem original_subject_keeps_entire_operand {a : source.algebra.carriers.AlgebraIndex}
    (subject : Subject s1 a) :
    (originalSubject source g base family incident subject).represented = subject.represented := by
  have same := feature_native_subject_keeps_original_operand source g base family incident
    (originalSubject source g base family incident subject)
  rw [native_subject_roundtrip source g base family incident subject] at same
  exact same.symm

/-- Equality of the raw Reply, before quotienting: all operations/status and
authority data already in that original answer are preserved. -/
theorem forward_raw_reply_is_identical {a : source.algebra.carriers.AlgebraIndex}
    (subject : Subject s0 a) (role : LedgerRole) (query : (originalProtocol source).AD role) :
    read (originalProtocol source)
      (featureNativeSubject source g base family incident subject).represented.frame role query =
      read (originalProtocol source) subject.represented.frame role query := by
  rw [feature_native_subject_keeps_original_operand source g base family incident subject]

theorem backward_raw_reply_is_identical {a : source.algebra.carriers.AlgebraIndex}
    (subject : Subject s1 a) (role : LedgerRole) (query : (originalProtocol source).AD role) :
    read (originalProtocol source)
      (originalSubject source g base family incident subject).represented.frame role query =
      read (originalProtocol source) subject.represented.frame role query := by
  rw [original_subject_keeps_entire_operand source g base family incident subject]

def originalAssembly {a : source.algebra.carriers.AlgebraIndex}
    {subject : Subject s1 a} (assembly : FeatureAssembly subject) :
    FeatureAssembly (originalSubject source g base family incident subject) where
  occurrence := assembly.occurrence
  endpoint := assembly.endpoint.trans
    (original_subject_keeps_entire_operand source g base family incident subject).symm

abbrev OriginalAssembled (a : source.algebra.carriers.AlgebraIndex) :=
  Σ subject : Subject s0 a, FeatureAssembly subject

abbrev NativeAssembled (a : source.algebra.carriers.AlgebraIndex) :=
  Σ subject : Subject s1 a, FeatureAssembly subject

def nativeAssembled (a : source.algebra.carriers.AlgebraIndex)
    (assembled : OriginalAssembled source g base family incident a) :
    NativeAssembled source g base family incident a :=
  ⟨featureNativeSubject source g base family incident assembled.1,
    featureNativeAssembly source g base family incident assembled.2⟩

def sourceAssembled (a : source.algebra.carriers.AlgebraIndex)
    (assembled : NativeAssembled source g base family incident a) :
    OriginalAssembled source g base family incident a :=
  ⟨originalSubject source g base family incident assembled.1,
    originalAssembly source g base family incident assembled.2⟩

theorem original_assembled_roundtrip (a : source.algebra.carriers.AlgebraIndex)
    (assembled : OriginalAssembled source g base family incident a) :
    sourceAssembled source g base family incident a
      (nativeAssembled source g base family incident a assembled) = assembled := by
  rcases assembled with ⟨⟨feature, occurrence, operand⟩, assembly⟩
  cases feature <;> rfl

theorem native_assembled_roundtrip (a : source.algebra.carriers.AlgebraIndex)
    (assembled : NativeAssembled source g base family incident a) :
    nativeAssembled source g base family incident a
      (sourceAssembled source g base family incident a assembled) = assembled := by
  rcases assembled with ⟨⟨feature, occurrence, operand⟩, assembly⟩
  cases feature <;> rfl

def assembledEquiv (a : source.algebra.carriers.AlgebraIndex) :
    OriginalAssembled source g base family incident a ≃ NativeAssembled source g base family incident a where
  toFun := nativeAssembled source g base family incident a
  invFun := sourceAssembled source g base family incident a
  left_inv := original_assembled_roundtrip source g base family incident a
  right_inv := native_assembled_roundtrip source g base family incident a

theorem forward_assembly_keeps_whole_occurrence (a : source.algebra.carriers.AlgebraIndex)
    (assembled : OriginalAssembled source g base family incident a) :
    (nativeAssembled source g base family incident a assembled).2.occurrence =
      assembled.2.occurrence := rfl

theorem backward_assembly_keeps_whole_occurrence (a : source.algebra.carriers.AlgebraIndex)
    (assembled : NativeAssembled source g base family incident a) :
    (sourceAssembled source g base family incident a assembled).2.occurrence =
      assembled.2.occurrence := rfl

def nativeProduct (product : ProductData m0) : ProductData m1 where
  sectors := product.sectors
  product := product.product
  coupled := product.coupled
  A := product.A
  C := product.C
  Z := product.Z
  V := product.V
  DefBase := product.DefBase

def originalProduct (product : ProductData m1) : ProductData m0 where
  sectors := product.sectors
  product := product.product
  coupled := product.coupled
  A := product.A
  C := product.C
  Z := product.Z
  V := product.V
  DefBase := product.DefBase

theorem original_product_roundtrip (product : ProductData m0) :
    originalProduct source g base family incident
      (nativeProduct source g base family incident product) = product := by
  cases product
  rfl

theorem native_product_roundtrip (product : ProductData m1) :
    nativeProduct source g base family incident
      (originalProduct source g base family incident product) = product := by
  cases product
  rfl

def productEquiv : ProductData m0 ≃ ProductData m1 where
  toFun := nativeProduct source g base family incident
  invFun := originalProduct source g base family incident
  left_inv := original_product_roundtrip source g base family incident
  right_inv := native_product_roundtrip source g base family incident

def nativeRepresentation (representation : RepresentationData m0) : RepresentationData m1 where
  parentProduct := nativeProduct source g base family incident representation.parentProduct
  A := representation.A
  RepLedger := representation.RepLedger
  ChWit := representation.ChWit
  C := representation.C
  Z := representation.Z
  V := representation.V
  DefBase := representation.DefBase

def originalRepresentation (representation : RepresentationData m1) : RepresentationData m0 where
  parentProduct := originalProduct source g base family incident representation.parentProduct
  A := representation.A
  RepLedger := representation.RepLedger
  ChWit := representation.ChWit
  C := representation.C
  Z := representation.Z
  V := representation.V
  DefBase := representation.DefBase

theorem original_representation_roundtrip (representation : RepresentationData m0) :
    originalRepresentation source g base family incident
      (nativeRepresentation source g base family incident representation) = representation := by
  cases representation
  rfl

theorem native_representation_roundtrip (representation : RepresentationData m1) :
    nativeRepresentation source g base family incident
      (originalRepresentation source g base family incident representation) = representation := by
  cases representation
  rfl

def representationEquiv : RepresentationData m0 ≃ RepresentationData m1 where
  toFun := nativeRepresentation source g base family incident
  invFun := originalRepresentation source g base family incident
  left_inv := original_representation_roundtrip source g base family incident
  right_inv := native_representation_roundtrip source g base family incident

theorem project_representation_square (product : ProductData m0) :
    nativeRepresentation source g base family incident (projectRepresentation m0 product) =
      projectRepresentation m1 (nativeProduct source g base family incident product) := rfl

section ActualSourceImage
variable (sector : base.earlier.SectorLedger) (product : base.earlier.ProductStatus sector)
  (coupled : base.earlier.CoupledLedger sector)
  (algebra : {a : source.algebra.carriers.AlgebraIndex // base.earlier.algebraQualified a})
  (chargeReady : base.earlier.chargeQualified C) (baseline : base.earlier.DefBase)

/-- Compute the same-source raw tuple, not eight independently chosen values.
Identification of these parent objects with the original SR2 survivor image
remains the original source-entry hypothesis; no standing follows from typing.
-/
def sourceProductData : ProductData m0 where
  sectors := sector
  product := product
  coupled := coupled
  A := algebra
  C := ⟨C, chargeReady⟩
  Z := full.sourceZ
  V := full
  DefBase := baseline

def sourceCandidate : RepresentationData m0 :=
  projectRepresentation m0 (sourceProductData source g base family incident
    sector product coupled algebra chargeReady baseline)

def nativeCandidate : RepresentationData m1 :=
  projectRepresentation m1 (nativeProduct source g base family incident
    (sourceProductData source g base family incident sector product coupled algebra chargeReady baseline))

theorem actual_candidate_comparison :
    representationEquiv source g base family incident
      (sourceCandidate source g base family incident sector product coupled algebra chargeReady baseline) =
    nativeCandidate source g base family incident sector product coupled algebra chargeReady baseline := rfl

theorem actual_candidate_keeps_source_baseline_and_residual :
    (nativeCandidate source g base family incident sector product coupled algebra chargeReady baseline).C.val = C ∧
    (nativeCandidate source g base family incident sector product coupled algebra chargeReady baseline).Z = full.sourceZ ∧
    (nativeCandidate source g base family incident sector product coupled algebra chargeReady baseline).V = full ∧
    (nativeCandidate source g base family incident sector product coupled algebra chargeReady baseline).DefBase = baseline :=
  ⟨rfl, rfl, rfl, rfl⟩
end ActualSourceImage

def fixedNativeKact (a : source.algebra.carriers.AlgebraIndex) : Prop :=
  ∀ code : ((s1).declarations a).Action,
    ActionAtLicence (originalProtocol source) (originalAlgRef source) a
      (((s1).declarations a).action code)
      (countedLicence (originalProtocol source) (originalAlgRef source) a (base.arguments a) code)

theorem original_action_laws_bind_new_source (a : source.algebra.carriers.AlgebraIndex) :
    fixedNativeKact source g base family incident a := by
  intro code
  exact original_action_laws_derive_fixed_condition (originalProtocol source) (originalAlgRef source) a
    (actionSlot (originalProtocol source) (originalAlgRef source) a (base.arguments a) code)
    (countedLicence (originalProtocol source) (originalAlgRef source) a (base.arguments a) code)

section ImageClauses
variable (sector : base.earlier.SectorLedger) (product : base.earlier.ProductStatus sector)
  (coupled : base.earlier.CoupledLedger sector)
  (algebra : {a : source.algebra.carriers.AlgebraIndex // base.earlier.algebraQualified a})
  (chargeReady : base.earlier.chargeQualified C) (baseline : base.earlier.DefBase)

def sourceImageKact (representation : RepresentationData m1) : Prop :=
  representation = nativeCandidate source g base family incident
    sector product coupled algebra chargeReady baseline ∧
  fixedNativeKact source g base family incident algebra.val

theorem action_clause_holds_on_actual_source_image :
    sourceImageKact source g base family incident sector product coupled algebra chargeReady baseline
      (nativeCandidate source g base family incident sector product coupled algebra chargeReady baseline) :=
  ⟨rfl, original_action_laws_bind_new_source source g base family incident algebra.val⟩

variable (original : OriginalCarrierWitnesses source)

def sourceImageKsub (representation : RepresentationData m1) : Prop :=
  representation = nativeCandidate source g base family incident
    sector product coupled algebra chargeReady baseline ∧
  ∀ i : family.inventory.Index, family.inventory.algebra i = algebra.val →
    NativeFiveConditions source original family i

theorem subcarrier_clause_holds_on_actual_source_image
    (p3 : OriginalP3SubcarrierQualified source original family) :
    sourceImageKsub source g base family incident sector product coupled algebra chargeReady baseline original
      (nativeCandidate source g base family incident sector product coupled algebra chargeReady baseline) :=
  ⟨rfl, fun i _ => original_qualified_p3_derives_native_five_conditions source original family p3 i⟩

theorem image_clauses_do_not_admit_independent_tuples
    (representation : RepresentationData m1)
    (qualified : sourceImageKact source g base family incident
      sector product coupled algebra chargeReady baseline representation ∨
      sourceImageKsub source g base family incident sector product coupled algebra chargeReady baseline
        original representation) :
    representation = nativeCandidate source g base family incident
      sector product coupled algebra chargeReady baseline := by
  rcases qualified with action | subcarrier
  · exact action.1
  · exact subcarrier.1
end ImageClauses

end AASC.SMOriginalSR3Presentation
