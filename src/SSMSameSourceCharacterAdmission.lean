import SSMSameSourceRatioResidual
import SSMOriginalPeriodicCharacter

/-! Original PSM4 Th11.1 / SR4 Def15.1 current source-character receiving.
Install both actual source images BEFORE qualification. The disjoint Lambda
and U1Like updates commute by construction, so one actual qualified point
carries578 character operations and587 Klat/owned-ratio residual readers.
Genuine complete original periodic output, original admission and source laws
remain inputs; no arbitrary Witness is certified as periodic and no global U1,
character-to-RedCh/baseline guard or full SR4/Mraw/root closure is claimed. -/
namespace AASC.SMSameSourceCharacterAdmission
open AASC.SMA5 AASC.SMA6 AASC.SMAnomaly AASC.SMChargeAttachment
  AASC.SMPreparedSource AASC.SMA4Origin AASC.SMA4Retention AASC.SMAbelianAction
  AASC.SMAuthoritativeRatio AASC.SMSourceChargeInput AASC.SMResidualRatio
  AASC.SMLatticeSource AASC.SMLatticeResidual AASC.SMLatticeComparison
  AASC.SMLatticeContinuation AASC.SMOriginalKlat
  AASC.SMSameSourceRatioResidual AASC.SMPeriodicCharacter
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


variable {nRatio : OriginalNativeProgramme (P := ratioP) V
    (canonicalInputs p s encoding J a sectors product coupled)
    (canonicalCoreInputs p s encoding V J a sectors product coupled (A := A) (baseline := baseline))}
  {srcChar : OriginalCharacterSource
    (core V (canonicalInputs p s encoding J a sectors product coupled)
      (canonicalCoreInputs p s encoding V J a sectors product coupled (A := A) (baseline := baseline)))}

/-- Both actual source-image fields are installed before q. All other fields
remain the same whole source data; no old qualified point is modified. -/
def combinedRest
    (srcChar : OriginalCharacterSource
      (core V (canonicalInputs p s encoding J a sectors product coupled)
        (canonicalCoreInputs p s encoding V J a sectors product coupled (A := A) (baseline := baseline))))
    (rest : OriginalChargeRest (modules V (canonicalInputs p s encoding J a sectors product coupled)).chargeSite) :=
  latticeRest (nativeSource nLat laws) (characterRest srcChar rest)

theorem disjoint_character_and_lattice_source_updates_commute :
    combinedRest (nLat := nLat) (laws := laws) srcChar rest =
      characterRest srcChar (latticeRest (nativeSource nLat laws) rest) := rfl

variable (q : OriginalSourceQualification
    (expandedQualifications p s encoding P J V a sectors product coupled dSchema g)
    (combinedRest (nLat := nLat) (laws := laws) srcChar rest) (ownedProgramme nRatio))
  (classSource : QualifiedClassSource originalClassQualification)

/-- Definitionally the SAME qualification, viewed at the other ordering of
source field construction. No predicate transport law or q-survival premise. -/
def characterView : OriginalSourceQualification
    (expandedQualifications p s encoding P J V a sectors product coupled dSchema g)
    (characterRest srcChar (latticeRest (nativeSource nLat laws) rest)) (ownedProgramme nRatio) := q

theorem character_view_is_same_source_point : receivePoint (characterView q) = receivePoint q := rfl

def Question : Type := CharacterQuestion (characterView q)

/-- Execute the actual inner source phase application/domain carried by the
question. Charge-class agreement does not identify inner and outer histories. -/
def reply (t : Question q) : CharacterAnswer (characterView q) t :=
  (nativePhaseReply t.occurrence.2 t.role t.probe,
    Quotient.mk _ (nativePhaseReply t.occurrence.2 t.role t.probe))

def readout (t : Question q) :=
  (t,(receivePoint q).parent.val.V,(receivePoint q).parent.val.Z,
    actualOriginalWitness (characterView q) t.use,reply q t)

theorem current_character_is_complete_original_source_image :
    (projectCharge (receivePoint q)).Char = sourceCharacterImage srcChar := rfl

theorem every_current_character_has_original_native_periodic_laws
    (u : CharacterUse (receivePoint q)) :
    NativeCharacterReadoutLaws (actualDatum (characterView q) u).data :=
  every_authoritative_character_derives_native_readout_laws (characterView q) u

theorem current_character_reply_matches_original_source_and_period_quotient (t : Question q) :
    (reply q t).1 = nativePhaseReply t.occurrence.2 t.role t.probe ∧
    (reply q t).2 = sourceProfile (actualDatum (characterView q) t.use).data
      t.occurrence.1 t.role t.probe ∧
    (reply q t).2 = nativeQuotientReadout (actualDatum (characterView q) t.use).data
      (actualDatum (characterView q) t.use).sourceLaw
        (Quotient.mk _ t.occurrence) t.role t.probe :=
  ⟨rfl,actual_character_reply_matches_whole_original_source (characterView q) t,
    actual_character_reply_is_owned_period_quotient_readout (characterView q) t⟩

theorem character_readout_keeps_current_whole_source_and_original_witness (t : Question q) :
    (readout q t).1 = t ∧ (readout q t).2.1 = V ∧
    (readout q t).2.2.1 = V.sourceZ ∧
    (readout q t).2.2.2.1 = actualOriginalWitness (characterView q) t.use := ⟨rfl,rfl,rfl,rfl⟩

theorem every_original_current_character_phase_has_actual_native_question
    (u : CharacterUse (receivePoint q))
    (phase : PhaseApplication (actualDatum (characterView q) u).data.programme)
    (r : LedgerRole) (probe : (modules V (canonicalInputs p s encoding J a sectors product coupled)).chargeSite.Query r) :
    ∃ lift : AASC.SMChargeNeutral.SingleLift (phaseRequest phase),
      (reply q (⟨u,⟨phase,lift⟩,r,probe⟩ : Question q)).1 = nativePhaseReply lift r probe :=
  every_original_character_application_query_has_actual_native_question (characterView q) u phase r probe

/-- Full original classified formation/admission for BOTH actual source inputs;
no substitution of a different source state with the same charge class. -/
theorem current_character_inner_and_outer_have_original_admission
    (u : CharacterUse (receivePoint q)) :
    Nonempty (OriginalOccurrence p (constructedOutput p s encoding) J a sectors product coupled A.val u.source.response) ∧
    Nonempty (OriginalOccurrence p (constructedOutput p s encoding) J a sectors product coupled A.val
      (innerUse (characterView q) u).response) :=
  every_actual_character_keeps_outer_and_inner_original_admission
    p (constructedOutput p s encoding) J a sectors product coupled (characterView q) u

/-- Current intrinsic source-image/operation/quotient receiver. Full SR4Def15.1
character-to-anomaly/residual/continuation incidence remains a separate duty. -/
def CurrentCharacterReceiver : Prop :=
  (projectCharge (receivePoint q)).Char = sourceCharacterImage srcChar ∧
  (∀ u : CharacterUse (receivePoint q),
    NativeCharacterReadoutLaws (actualDatum (characterView q) u).data ∧
    Nonempty (OriginalOccurrence p (constructedOutput p s encoding) J a sectors product coupled A.val u.source.response) ∧
    Nonempty (OriginalOccurrence p (constructedOutput p s encoding) J a sectors product coupled A.val
      (innerUse (characterView q) u).response)) ∧
  (∀ t : Question q,
    (reply q t).2 = sourceProfile (actualDatum (characterView q) t.use).data t.occurrence.1 t.role t.probe ∧
    (reply q t).2 = nativeQuotientReadout (actualDatum (characterView q) t.use).data
      (actualDatum (characterView q) t.use).sourceLaw (Quotient.mk _ t.occurrence) t.role t.probe ∧
    (readout q t).1 = t ∧ (readout q t).2.1 = V ∧ (readout q t).2.2.1 = V.sourceZ) ∧
  ∀ (u : CharacterUse (receivePoint q))
    (phase : PhaseApplication (actualDatum (characterView q) u).data.programme)
    (r : LedgerRole) (probe : (modules V (canonicalInputs p s encoding J a sectors product coupled)).chargeSite.Query r),
    ∃ lift : AASC.SMChargeNeutral.SingleLift (phaseRequest phase),
      (reply q (⟨u,⟨phase,lift⟩,r,probe⟩ : Question q)).1 = nativePhaseReply lift r probe

theorem current_complete_character_receiver_is_constructed : CurrentCharacterReceiver q := by
  refine ⟨current_character_is_complete_original_source_image q,?_,?_,
    every_original_current_character_phase_has_actual_native_question q⟩
  · intro u
    exact ⟨every_current_character_has_original_native_periodic_laws q u,
      current_character_inner_and_outer_have_original_admission q u⟩
  · intro t
    have h := current_character_reply_matches_original_source_and_period_quotient q t
    have retained := character_readout_keeps_current_whole_source_and_original_witness q t
    exact ⟨h.2.1,h.2.2,retained.1,retained.2.1,retained.2.2.1⟩

/-- The original587 source-bound ratio/NF receiver and586Klat now coexist with
actual578 source-character operations on ONE q and ONE whole V. -/
theorem same_source_character_Klat_and_owned_ratio_receiver
    (physicalAdmission : OriginalAssemblyStanding y d0.assemble) :
    CurrentCharacterReceiver q ∧ AASC.SMOriginalKlat.Klat
      (rest := characterRest srcChar rest) q classSource ∧
    AASC.SMSameSourceRatioResidual.FullRatioResidual
      (rest := characterRest srcChar rest) q :=
  ⟨current_complete_character_receiver_is_constructed q,
    same_source_Klat_and_full_ratio_residual
      (rest := characterRest srcChar rest) q classSource physicalAdmission⟩

end AASC.SMSameSourceCharacterAdmission
