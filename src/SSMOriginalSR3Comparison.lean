import SSMOriginalSubcarrierQualification

/-!
Original same-source product attachment, received from the actual 702/704
inventory and its original pre-filter incidence. The native witness carrier
is the total space of FEATURE-LEVEL original parent receipts. An uninvoked
declaration needs no fabricated call, and its original attachment is retained.
Actual subjects and A6 assemblies are transported only when supplied.
Original Kprod/authority remain upstream conditional source inputs; native
incidence and its coverage are derived, not fields or new root premises.
-/
namespace AASC.SMOriginalSR3Comparison
open AASC.SMA5 AASC.SMA6 AASC.SMPreparedSource AASC.SMChargeAttachment
  AASC.SMA4Origin AASC.SMA4Retention AASC.SMOriginalAlgebraImage
  AASC.SMNativeA6Incidence AASC.SMWholeSourceReader AASC.SMContextAlgebraicReader
  AASC.SMOriginalSR3CarrierIncidence AASC.SMOriginalSR3SourceExtraction
  AASC.SMOriginalSR3OperationObservation AASC.SMOriginalSR3NativeObservation
  AASC.SMOriginalSR3ActionQualification AASC.SMOriginalFullSR3Source
  AASC.SMOriginalSubcarrierQualification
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

/-- An original feature attachment, including its original SR2 role and SAME
joint-ledger receipt. No invocation, selected output or role rank is assumed.
-/
structure OriginalFeatureAttachment (sector : base.earlier.SectorLedger)
    (product : base.earlier.ProductStatus sector) (coupled : base.earlier.CoupledLedger sector) where
  algebra : source.algebra.carriers.AlgebraIndex
  feature : Feature (originalProtocol source) (originalAlgRef source) algebra g
    (joinedDeclarations source g base family algebra)
  originalRole : base.earlier.ProductRole sector product coupled
  receipt : incident sector product coupled algebra feature originalRole

def featureAttachmentAddress {sector : base.earlier.SectorLedger}
    {product : base.earlier.ProductStatus sector} {coupled : base.earlier.CoupledLedger sector}
    (attachment : OriginalFeatureAttachment source g base family incident sector product coupled) :
    Σ a : source.algebra.carriers.AlgebraIndex,
      Feature (originalProtocol source) (originalAlgRef source) a g
        (joinedDeclarations source g base family a) :=
  ⟨attachment.algebra, attachment.feature⟩

def featureAttachmentEarlier : EarlierInputs (originalProtocol source) (originalAlgRef source) g where
  SectorLedger := base.earlier.SectorLedger
  ProductStatus := base.earlier.ProductStatus
  CoupledLedger := base.earlier.CoupledLedger
  ProductRole := OriginalFeatureAttachment source g base family incident
  algebraQualified := base.earlier.algebraQualified
  repLedger := base.earlier.repLedger
  repLedgerSource := base.earlier.repLedgerSource
  chLedger := base.earlier.chLedger
  chLedgerSource := base.earlier.chLedgerSource
  chargeQualified := base.earlier.chargeQualified
  DefBase := base.earlier.DefBase

/-- The actual 704 source declarations remain unchanged. Native roles are the
constructed original receipt total space; incidence is its extraction fibre.
-/
def featureAttachmentSource : FullSource (originalProtocol source) (originalAlgRef source) g C full where
  earlier := featureAttachmentEarlier source g base family incident
  anomalySchema := base.anomalySchema
  declarations := joinedDeclarations source g base family
  ProductIncident := fun _ _ _ a feature attachment =>
    PLift (featureAttachmentAddress source g base family incident attachment = ⟨a, feature⟩)

theorem feature_source_keeps_original_declarations (a : source.algebra.carriers.AlgebraIndex) :
    (featureAttachmentSource source g base family incident).declarations a =
      (joinedNativeFullSource source g base family incident).declarations a := rfl

theorem feature_receipts_construct_full_native_incidence
    (sector : base.earlier.SectorLedger) (product : base.earlier.ProductStatus sector)
    (coupled : base.earlier.CoupledLedger sector) (a : source.algebra.carriers.AlgebraIndex)
    (original : FullKprod (joinedNativeFullSource source g base family incident)
      sector product coupled a) :
    FullKprod (featureAttachmentSource source g base family incident) sector product coupled a := by
  intro feature
  obtain ⟨role, receipt⟩ := original feature
  exact ⟨⟨⟨a, feature, role, receipt⟩, ⟨rfl⟩⟩⟩

theorem full_native_incidence_reflects_feature_receipts
    (sector : base.earlier.SectorLedger) (product : base.earlier.ProductStatus sector)
    (coupled : base.earlier.CoupledLedger sector) (a : source.algebra.carriers.AlgebraIndex)
    (native : FullKprod (featureAttachmentSource source g base family incident)
      sector product coupled a) :
    FullKprod (joinedNativeFullSource source g base family incident) sector product coupled a := by
  intro feature
  obtain ⟨⟨j, originalFeature, role, receipt⟩, same⟩ := native feature
  have sameAddress := same.down
  change (⟨j, originalFeature⟩ : Σ a : source.algebra.carriers.AlgebraIndex,
    Feature (originalProtocol source) (originalAlgRef source) a g
      (joinedDeclarations source g base family a)) = ⟨a, feature⟩ at sameAddress
  cases sameAddress
  exact ⟨⟨role, receipt⟩⟩

theorem original_feature_incidence_exact
    (sector : base.earlier.SectorLedger) (product : base.earlier.ProductStatus sector)
    (coupled : base.earlier.CoupledLedger sector) (a : source.algebra.carriers.AlgebraIndex) :
    FullKprod (featureAttachmentSource source g base family incident) sector product coupled a ↔
      FullKprod (joinedNativeFullSource source g base family incident) sector product coupled a :=
  ⟨full_native_incidence_reflects_feature_receipts source g base family incident sector product coupled a,
    feature_receipts_construct_full_native_incidence source g base family incident sector product coupled a⟩

/-- This original 556 consumer needs only already-retained CarrierUse data.
No call or nonempty domain for an unused Sub/action declaration is required.
-/
theorem original_feature_receipts_cover_actual_native_response
    (sector : base.earlier.SectorLedger) (product : base.earlier.ProductStatus sector)
    (coupled : base.earlier.CoupledLedger sector) (a : source.algebra.carriers.AlgebraIndex)
    (original : FullKprod (joinedNativeFullSource source g base family incident)
      sector product coupled a)
    (z : (sourceModules (featureAttachmentSource source g base family incident)).Response a)
    (retained : (sourceModules (featureAttachmentSource source g base family incident)).retainedResponse a z) :
    Nonempty (Σ role : (sourceModules (featureAttachmentSource source g base family incident)).ProductRole
      sector product coupled,
      (sourceModules (featureAttachmentSource source g base family incident)).productIncidence
        sector product coupled a z role) :=
  original_full_Kprod_derives_native_coverage
    (featureAttachmentSource source g base family incident) sector product coupled a
    (feature_receipts_construct_full_native_incidence source g base family incident
      sector product coupled a original) z retained

def featureNativeOccurrence (a : source.algebra.carriers.AlgebraIndex)
    (feature : Feature (originalProtocol source) (originalAlgRef source) a g
      (joinedDeclarations source g base family a))
    (occurrence : FeatureOccurrence (s := joinedNativeFullSource source g base family incident) feature) :
    FeatureOccurrence (s := featureAttachmentSource source g base family incident) feature := by
  cases feature <;> exact occurrence

def featureNativeOperand (a : source.algebra.carriers.AlgebraIndex)
    (feature : Feature (originalProtocol source) (originalAlgRef source) a g
      (joinedDeclarations source g base family a))
    (occurrence : FeatureOccurrence (s := joinedNativeFullSource source g base family incident) feature)
    (operand : SubjectIndex (s := joinedNativeFullSource source g base family incident) feature occurrence) :
    SubjectIndex (s := featureAttachmentSource source g base family incident) feature
      (featureNativeOccurrence source g base family incident a feature occurrence) := by
  cases feature <;> exact operand

def featureNativeSubject {a : source.algebra.carriers.AlgebraIndex}
    (original : Subject (joinedNativeFullSource source g base family incident) a) :
    Subject (featureAttachmentSource source g base family incident) a where
  feature := original.feature
  occurrence := featureNativeOccurrence source g base family incident a original.feature original.occurrence
  operand := featureNativeOperand source g base family incident a
    original.feature original.occurrence original.operand

theorem feature_native_subject_keeps_original_operand {a : source.algebra.carriers.AlgebraIndex}
    (original : Subject (joinedNativeFullSource source g base family incident) a) :
    (featureNativeSubject source g base family incident original).represented = original.represented := by
  rcases original with ⟨feature, occurrence, operand⟩
  cases feature <;> try rfl
  all_goals
    cases operand <;> rfl

theorem feature_native_read_keeps_original_answer {a : source.algebra.carriers.AlgebraIndex}
    (original : Subject (joinedNativeFullSource source g base family incident) a)
    (role : LedgerRole) (query : (originalProtocol source).AD role) :
    nativeFeatureRead (featureNativeSubject source g base family incident original) role query =
      nativeFeatureRead original role query := by
  unfold nativeFeatureRead
  rw [feature_native_subject_keeps_original_operand source g base family incident original]

def featureNativeAssembly {a : source.algebra.carriers.AlgebraIndex}
    {original : Subject (joinedNativeFullSource source g base family incident) a}
    (assembly : FeatureAssembly original) :
    FeatureAssembly (featureNativeSubject source g base family incident original) where
  occurrence := assembly.occurrence
  endpoint := assembly.endpoint.trans
    (feature_native_subject_keeps_original_operand source g base family incident original).symm

theorem feature_native_assembly_keeps_original_formation {a : source.algebra.carriers.AlgebraIndex}
    {original : Subject (joinedNativeFullSource source g base family incident) a}
    (assembly : FeatureAssembly original) :
    (featureNativeAssembly source g base family incident assembly).occurrence.input =
      assembly.occurrence.input := rfl

end AASC.SMOriginalSR3Comparison
