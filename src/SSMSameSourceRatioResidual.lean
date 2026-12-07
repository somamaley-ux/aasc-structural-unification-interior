import SSMOriginalKlatConjunction

/-! Original SR4 Def14.1/Th14.2 and Th20.1: the SAME generated point must
receive its original ratio programme and owned RedCh readers. The programme
is constructed before qualification from the original E-only programme and
its licensed native half. No programme-equality certificate, finished Klat,
raw/NF square or post-reduction survival conclusion is an input.
All original source qualification, complete probe/domain/decoder and physical
assembly hypotheses remain explicit. This closes the simultaneous receiving
leg; it does not assert full Krat, all-feature Kres, Mraw or root closure. -/
namespace AASC.SMSameSourceRatioResidual
open AASC.SMA5 AASC.SMA6 AASC.SMAnomaly AASC.SMChargeAttachment
  AASC.SMPreparedSource AASC.SMA4Origin AASC.SMA4Retention AASC.SMAbelianAction
  AASC.SMAuthoritativeRatio AASC.SMSourceChargeInput AASC.SMResidualRatio
  AASC.SMLatticeSource AASC.SMLatticeResidual AASC.SMLatticeComparison
  AASC.SMLatticeContinuation AASC.SMOriginalKlat
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {I : Type} {D : I} {y : OriginalYD I D}
  {d0 : OriginalPreparation y} {R0 : ResponseGraphs d0.particles}
  {p : Programme R0 d0.formation} {s : OriginalStateFormation (d0 := d0) R0}
  {encoding : OriginalEncoding p s} {P : RawProgramme (prepared p s encoding)}
  {J : OriginalSourceRelations p}
  {a : OriginalModuleInputs (source (prepared p s encoding))}
  {sectors : a.SectorLedger} {product : a.ProductStatus sectors} {coupled : a.CoupledLedger sectors}
  {A : {A : a.Algebra // a.algebraQualified A}}
  {zSchema : AnAlgRefSchema (p := p) (s := s) (encoding := encoding)
    (P := P) (J := J) (a := a) (sectors := sectors) (product := product) (coupled := coupled) (A := A)}
  {originalQualification : AnAlgRefOutput zSchema → Prop}
  {classSchema : ClassSchema (p := p) (s := s) (encoding := encoding) (P := P)}
  {originalClassQualification : ClassSourceOutput classSchema → Prop}
  {ratioP : OriginalProgramme (prepared p s encoding)}
  {S : OriginalRedChSignature (prepared p s encoding) ratioP}
  {L : SchemaFamily P}
  {other : OtherResidualCarriers (prepared p s encoding) (QualifiedSourceZ originalQualification)}
  {V : OriginalFullV (prepared p s encoding) (QualifiedSourceZ originalQualification)
    (sourceCarriers (extendedSignature S P L) other)}
  {baseline : a.DefBase}
  {dSchema : BaselineSchema p s encoding P J a.DefBase}
  {g : OriginalQualifications (modules V (canonicalInputs p s encoding J a sectors product coupled))}
  {nLat : NativeProgramme (V := V) (a := canonicalInputs p s encoding J a sectors product coupled)
    (c := canonicalCoreInputs p s encoding V J a sectors product coupled (A := A) (baseline := baseline)) P}
  {laws : RawClosure P}
  {rest : OriginalChargeRest (modules V (canonicalInputs p s encoding J a sectors product coupled)).chargeSite}

/-- The actual E-only/source-native programme of THIS ratioP and owned RedCh,
installed before q. These are the original partial operations, not supplied
matching equations between an unrelated ratio programme and this source. -/
def ownedProgramme
    (nRatio : OriginalNativeProgramme (P := ratioP) V
      (canonicalInputs p s encoding J a sectors product coupled)
      (canonicalCoreInputs p s encoding V J a sectors product coupled (A := A) (baseline := baseline))) :=
  AASC.SMResidualRatio.programme nRatio

variable {nRatio : OriginalNativeProgramme (P := ratioP) V
    (canonicalInputs p s encoding J a sectors product coupled)
    (canonicalCoreInputs p s encoding V J a sectors product coupled (A := A) (baseline := baseline))}
  (q : OriginalSourceQualification
    (expandedQualifications p s encoding P J V a sectors product coupled dSchema g)
    (latticeRest (nativeSource nLat laws) rest) (ownedProgramme nRatio))
  (classSource : QualifiedClassSource originalClassQualification)

/-- ALL current RatioUses and their complete ORIGINAL residual probe family.
No lattice-fiber, positive-status or successful-readout restriction is applied. -/
def Query : Type := Σ u : RatioUse (receivePoint q), ResidualProbe (n := nRatio) q u

def receiveQuery (u : RatioUse (receivePoint q)) (t : ResidualProbe (n := nRatio) q u) : Query q := ⟨u,t⟩

def sourceVariation (t : Query q) := sourceVariationOf (n := nRatio) q t.1

def actualQuery (t : Query q) :=
  (receivePoint q).parent.val.V.redCh.actualQuery (sourceVariation q t) t.2

def variedQuery (t : Query q) :=
  (receivePoint q).parent.val.V.redCh.variedQuery (sourceVariation q t) t.2

/-- Both readers execute the point's own queries against its own actual NF;
the decoder is from the same whole original RedCh slot and source variation. -/
def actualNFReply (t : Query q) :=
  actualDecode (receivePoint q).parent.val.V.redCh (sourceVariation q t) t.2
    (normalChargeReply (prepared p s encoding) (actualQuery q t)
      (nfProjection (receivePoint q).parent.val.V))

def variedNFReply (t : Query q) :=
  variedDecode (receivePoint q).parent.val.V.redCh (sourceVariation q t) t.2
    (normalChargeReply (prepared p s encoding) (variedQuery q t)
      (nfProjection (receivePoint q).parent.val.V))

/-- Raw residual-source replies use the SAME RedCh queries and retained
charge class. No representative is selected and no pre-reduction ratio
distinction is assumed to survive reduction. -/
def actualRawReply (t : Query q) :=
  actualDecode V.redCh (sourceVariation q t) t.2
    (chargeReadClass (prepared p s encoding).reduction (actualQuery q t)
      (candidate (prepared p s encoding)).val.1.charge)

def variedRawReply (t : Query q) :=
  variedDecode V.redCh (sourceVariation q t) t.2
    (chargeReadClass (prepared p s encoding).reduction (variedQuery q t)
      (candidate (prepared p s encoding)).val.1.charge)

def readout (t : Query q) :=
  (t,(receivePoint q).parent.val.V,(receivePoint q).parent.val.Z,sourceVariation q t,
    actualQuery q t,variedQuery q t,actualNFReply q t,variedNFReply q t)

theorem every_current_ratio_keeps_entire_original_residual_family
    (u : RatioUse (receivePoint q)) :
    ResidualProbe (n := nRatio) q u =
      S.Probe (candidate (prepared p s encoding)).val
        (AASC.SMResidualRatio.forgetVariation (n := nRatio) u.witnessed.val) := rfl

theorem query_receiving_preserves_entire_authoritative_token_and_domain
    (u : RatioUse (receivePoint q)) (t : ResidualProbe (n := nRatio) q u) :
    (receiveQuery q u t).1 = u ∧ HEq (receiveQuery q u t).2 t := ⟨rfl,HEq.rfl⟩

theorem readout_uses_same_whole_V_and_source_Z (t : Query q) :
    (readout q t).1 = t ∧ (readout q t).2.1 = V ∧
    (readout q t).2.2.1 = V.sourceZ := ⟨rfl,rfl,rfl⟩

theorem actual_owned_NF_reader_is_original_raw_reply (t : Query q) :
    actualNFReply q t = actualRawReply q t :=
  native_actual_is_original_raw_reply (n := nRatio) q t.1 t.2

theorem varied_owned_NF_reader_is_original_raw_reply (t : Query q) :
    variedNFReply q t = variedRawReply q t :=
  native_varied_is_original_raw_reply (n := nRatio) q t.1 t.2

/-- Full-family distinction/collapse remain conditional alternatives; there is
no status classifier or conversion from one successful comparison to collapse. -/
theorem every_ratio_keeps_exact_original_residual_status_scope
    (u : RatioUse (receivePoint q)) :
    (Nonempty (NativeDistinction (n := nRatio) q u) ↔ Nonempty (RawDistinction (n := nRatio) q u)) ∧
    (NativeCollapse (n := nRatio) q u ↔ RawCollapse (n := nRatio) q u) :=
  ⟨residual_distinction_iff_original_raw_distinction (n := nRatio) q u,
    residual_collapse_iff_all_original_raw_probes_agree (n := nRatio) q u⟩

def FullRatioResidual : Prop :=
  (∀ u : RatioUse (receivePoint q),
    ResidualProbe (n := nRatio) q u = S.Probe (candidate (prepared p s encoding)).val
      (AASC.SMResidualRatio.forgetVariation (n := nRatio) u.witnessed.val)) ∧
  (∀ t : Query q,
    actualNFReply q t = actualRawReply q t ∧ variedNFReply q t = variedRawReply q t ∧
    (readout q t).1 = t ∧ (readout q t).2.1 = V ∧ (readout q t).2.2.1 = V.sourceZ) ∧
  ∀ u : RatioUse (receivePoint q),
    (sourceVariationOf (n := nRatio) q u = AASC.SMResidualRatio.forgetVariation (n := nRatio) u.witnessed.val) ∧
    (Nonempty (NativeDistinction (n := nRatio) q u) ↔ Nonempty (RawDistinction (n := nRatio) q u)) ∧
    (NativeCollapse (n := nRatio) q u ↔ RawCollapse (n := nRatio) q u)

theorem all_current_ratio_residual_queries_are_bound_to_owned_source : FullRatioResidual q := by
  refine ⟨every_current_ratio_keeps_entire_original_residual_family q,?_,?_⟩
  · intro t
    exact ⟨actual_owned_NF_reader_is_original_raw_reply q t,
      varied_owned_NF_reader_is_original_raw_reply q t,
      readout_uses_same_whole_V_and_source_Z q t⟩
  · intro u
    exact ⟨rfl,every_ratio_keeps_exact_original_residual_status_scope q u⟩

/-- The missing simultaneous instance: SAME q, SAME full V/owned RedCh,
SAME original ratio programme and all current RatioUses. Klat and the reader
square are derived, not separately supplied conclusions on unrelated points. -/
theorem same_source_Klat_and_full_ratio_residual
    (physicalAdmission : OriginalAssemblyStanding y d0.assemble) :
    AASC.SMOriginalKlat.Klat q classSource ∧ FullRatioResidual q :=
  ⟨all_seven_original_Klat_consumer_clauses q classSource physicalAdmission,
    all_current_ratio_residual_queries_are_bound_to_owned_source q⟩

end AASC.SMSameSourceRatioResidual
