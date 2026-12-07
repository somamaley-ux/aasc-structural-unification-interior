import SSMOriginalCharacterPeriod

/-! A6 Def5.6/5.9,6.1/15.1 and PSM6 section5.2/11 source receiving.
An actual finite invocation probes the SAME whole admitted reduced ledger.
It is not assigned a new ReductionAt at an unrelated observation formation.
The original primitive592 operation/complete-domain interpretation remains
an ORIGINAL conditional input. No new source compiler, closure law, finished
readback equation, producer or positive/retirement premise is received.
All output fields below are COMPUTED from that same original reduction and
actual operation. The current NF square is derived by quotient computation.
This exposes a factorization already entailed by accepted592; it is not a
new source-producer, character-standing, retirement or full-predicate result. -/
namespace AASC.SMCharacterInvocation
open AASC.SMA5 AASC.SMA6 AASC.SMAnomaly AASC.SMChargeAttachment
  AASC.SMPreparedSource AASC.SMA4Origin AASC.SMA4Retention AASC.SMAbelianAction
  AASC.SMChargeNeutral AASC.SMAuthoritativeRatio AASC.SMSourceChargeInput
  AASC.SMResidualRatio AASC.SMLatticeSource AASC.SMLatticeResidual
  AASC.SMLatticeComparison AASC.SMLatticeContinuation AASC.SMOriginalKlat
  AASC.SMSameSourceRatioResidual AASC.SMPeriodicCharacter
  AASC.SMCompleteCharacterSource AASC.SMCharacterAnomaly
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {I : Type} {D : I} {y : OriginalYD I D}

open AASC.SMCharacterResidual

section Source
variable {d0 : OriginalPreparation y} {o : AASC.SMCharacterOperation.OriginalOperations d0.particles}
  {p : Programme (AASC.SMCharacterOperation.graphs o) d0.formation}
  {s : OriginalStateFormation (d0 := d0) (AASC.SMCharacterOperation.graphs o)}
  {encoding : OriginalEncoding p s} {J : OriginalSourceRelations p}
  {a : OriginalModuleInputs (source (prepared p s encoding))}
  {sectors : a.SectorLedger} {product : a.ProductStatus sectors} {coupled : a.CoupledLedger sectors}
  (raw : OriginalRawSource p (constructedOutput p s encoding))
  (base : AbelianRefinement (source (prepared p s encoding)).chargeSite)


variable {raw base}
  (H : SourceSchema (J := J) (a := a) (sectors := sectors)
    (product := product) (coupled := coupled) raw base
    (prepared p s encoding).refinement
    (candidate (prepared p s encoding)).val (candidate (prepared p s encoding)).property)

/-- OUTPUT only, indexed by the exact original invocation. It receives no new
law/producer or witness: evaluateOriginal below computes every field. The
history retains ALL original record/domain/comparison/request/Type authority.
Status and restriction are the original source value's actual projections. -/
structure Evaluation (z : SourceOutput H) (w : Active H z) where
  formation : Formation y
  reductionOutput : ReductionAt (prepared p s encoding).reduction formation
  history : Active H z
  status : H.Status
  restriction : H.Restriction w.record w.domain
  ports : RawPort (p := p) (s := s) (encoding := encoding)
      (H.Answer w.record w.domain) (H.answerEq w.record w.domain) ×
    RawPort (p := p) (s := s) (encoding := encoding)
      (H.Answer w.record w.domain) (H.answerEq w.record w.domain)
  left : H.Answer w.record w.domain
  right : H.Answer w.record w.domain

/-- Execute the actual ORIGINAL operation, then the actual A6 reduced raw
charge reader and its ORIGINAL extraction. No result is selected from a graph,
no per-phase source class is identified with the whole candidate charge. -/
def evaluateOriginal (z : SourceOutput H) (w : Active H z) : Evaluation H z w :=
  let ports := sourcePort H z w
  { formation := (prepared p s encoding).formation
    reductionOutput := (prepared p s encoding).actual
    history := w
    status := z.status w.record
    restriction := z.restriction w.record w.domain
    ports := ports
    left := ports.1.extract ((prepared p s encoding).reduction.chargeRead
      (prepared p s encoding).actual.charge ports.1.query)
    right := ports.2.extract ((prepared p s encoding).reduction.chargeRead
      (prepared p s encoding).actual.charge ports.2.query) }

theorem evaluation_uses_original_whole_formation (z : SourceOutput H) (w : Active H z) :
    (evaluateOriginal H z w).formation = (prepared p s encoding).formation := rfl

theorem evaluation_retains_actual_original_response_receipt (z : SourceOutput H) (w : Active H z) :
    (evaluateOriginal H z w).reductionOutput = (prepared p s encoding).actual := rfl

theorem evaluation_retains_complete_original_invocation (z : SourceOutput H) (w : Active H z) :
    (evaluateOriginal H z w).history = w ∧
    (evaluateOriginal H z w).status = z.status w.record ∧
    (evaluateOriginal H z w).restriction = z.restriction w.record w.domain := ⟨rfl,rfl,rfl⟩

theorem evaluation_executes_owned_original_operation (z : SourceOutput H) (w : Active H z) :
    (evaluateOriginal H z w).ports =
      H.execute z.operation (originalPair H z w) w.record w.domain w.comparison w.request w.authority := rfl

end Source

section Current
open AASC.SMAnomaly AASC.SMLatticeSource AASC.SMLatticeContinuation
  AASC.SMOriginalKlat AASC.SMSameSourceRatioResidual

variable {d0 : OriginalPreparation y} {o : AASC.SMCharacterOperation.OriginalOperations d0.particles}
  {p : Programme (AASC.SMCharacterOperation.graphs o) d0.formation}
  {s : OriginalStateFormation (d0 := d0) (AASC.SMCharacterOperation.graphs o)}
  {encoding : OriginalEncoding p s} {P : AASC.SMLatticeResidual.RawProgramme (prepared p s encoding)}
  {J : OriginalSourceRelations p}
  {a : OriginalModuleInputs (source (prepared p s encoding))}
  {sectors : a.SectorLedger} {product : a.ProductStatus sectors} {coupled : a.CoupledLedger sectors}
  {A : {A : a.Algebra // a.algebraQualified A}}
  {raw : OriginalRawSource p (constructedOutput p s encoding)}
  {base : AbelianRefinement (source (prepared p s encoding)).chargeSite}
  {recipe : OriginalCharacterAnomalyRecipe (p := p) (s := s) (encoding := encoding)
    (P := P) (J := J) (a := a) (sectors := sectors) (product := product) (coupled := coupled)
    (A := A) raw base}
  {originalQualification : AnAlgRefOutput (sourceSchema recipe) → Prop}
  {classSchema : ClassSchema (p := p) (s := s) (encoding := encoding) (P := P)}
  {originalClassQualification : ClassSourceOutput classSchema → Prop}
  {ratioP : OriginalProgramme (prepared p s encoding)}
  {S : OriginalRedChSignature (prepared p s encoding) ratioP}
  {H : SourceFamily (J := J) (a := a) (sectors := sectors) (product := product) (coupled := coupled) (raw := raw) (base := base)}
  {L : SchemaFamily P}
  {other : OtherResidualCarriers (prepared p s encoding) (QualifiedSourceZ originalQualification)}
  {V : OriginalFullV (prepared p s encoding) (QualifiedSourceZ originalQualification)
    (sourceCarriers (extendedSignature (characterSignature S H) P L) other)}
  {baseline : a.DefBase} {dSchema : BaselineSchema p s encoding P J a.DefBase}
  {g : OriginalQualifications (modules V (canonicalInputs p s encoding J a sectors product coupled))}
  {nLat : NativeProgramme (V := V) (a := canonicalInputs p s encoding J a sectors product coupled)
    (c := canonicalCoreInputs p s encoding V J a sectors product coupled (A := A) (baseline := baseline)) P}
  {laws : RawClosure P}
  {rest : OriginalChargeRest (modules V (canonicalInputs p s encoding J a sectors product coupled)).chargeSite}
  {nRatio : OriginalNativeProgramme (P := ratioP) V
    (canonicalInputs p s encoding J a sectors product coupled)
    (canonicalCoreInputs p s encoding V J a sectors product coupled (A := A) (baseline := baseline))}
  (initial : ∀ w, MemberLift (V := V) (a := canonicalInputs p s encoding J a sectors product coupled)
    (c := canonicalCoreInputs p s encoding V J a sectors product coupled (A := A) (baseline := baseline))
    (raw.programme w).inputIndex (raw.programme w).inputState)
  (realization : ∀ w, AASC.SMCharacterOperation.NativeRealization p (constructedOutput p s encoding)
    V (canonicalInputs p s encoding J a sectors product coupled)
    (core V (canonicalInputs p s encoding J a sectors product coupled)
      (canonicalCoreInputs p s encoding V J a sectors product coupled (A := A) (baseline := baseline)))
    (raw.programme w).family)


variable (q : OriginalSourceQualification
  (expandedQualifications p s encoding P J V a sectors product coupled dSchema g)
  (currentRest (raw := raw) (base := base) (nLat := nLat) (laws := laws)
    (rest := sharedSourceRest (base := base) rest) initial realization) (ownedProgramme nRatio))



def originalEvaluation (w : Query (initial := initial) (realization := realization) q) :=
  evaluateOriginal (OwnedSchema (H := H))
    (ownedOutput (initial := initial) (realization := realization) q) w

def originalLeft (w : Query (initial := initial) (realization := realization) q) :=
  Quotient.mk ((OwnedSchema (H := H)).answerEq w.record w.domain)
    (originalEvaluation (initial := initial) (realization := realization) q w).left

def originalRight (w : Query (initial := initial) (realization := realization) q) :=
  Quotient.mk ((OwnedSchema (H := H)).answerEq w.record w.domain)
    (originalEvaluation (initial := initial) (realization := realization) q w).right

/-- The original source evaluation uses the SAME original br receipt and
whole formation at each actual registered probe invocation. The frame remains
in the invocation history, not substituted for the source preparation. -/
theorem current_invocation_has_same_actual_A6_source_output
    (w : Query (initial := initial) (realization := realization) q) :
    (originalEvaluation (initial := initial) (realization := realization) q w).formation =
      (prepared p s encoding).formation ∧
    (originalEvaluation (initial := initial) (realization := realization) q w).reductionOutput =
      (prepared p s encoding).actual ∧
    (originalEvaluation (initial := initial) (realization := realization) q w).history = w := ⟨rfl,rfl,rfl⟩

theorem left_current_NF_is_original_A6_raw_probe_extraction
    (w : Query (initial := initial) (realization := realization) q) :
    leftNormalized (initial := initial) (realization := realization) q w =
      originalLeft (initial := initial) (realization := realization) q w := by
  rw [left_normalized_decoder_is_actual_raw_reduced_reply]
  rfl

theorem right_current_NF_is_original_A6_raw_probe_extraction
    (w : Query (initial := initial) (realization := realization) q) :
    rightNormalized (initial := initial) (realization := realization) q w =
      originalRight (initial := initial) (realization := realization) q w := by
  rw [right_normalized_decoder_is_actual_raw_reduced_reply]
  rfl

/-- Source-qualified whole-ledger factorization, without a new matching-law
input. Primitive original producer interpretation remains conditional; this
does not independently construct its phase/query incidence or a branch. -/
theorem same_source_actual_invocation_and_current_NF_factorization
    (w : Query (initial := initial) (realization := realization) q) :
    (originalEvaluation (initial := initial) (realization := realization) q w).reductionOutput =
      (prepared p s encoding).actual ∧
    (originalEvaluation (initial := initial) (realization := realization) q w).history = w ∧
    (originalEvaluation (initial := initial) (realization := realization) q w).ports =
      (OwnedSchema (H := H)).execute
        (ownedOutput (initial := initial) (realization := realization) q).operation
        (ownedPair (initial := initial) (realization := realization) q w)
        w.record w.domain w.comparison w.request w.authority ∧
    leftNormalized (initial := initial) (realization := realization) q w =
      originalLeft (initial := initial) (realization := realization) q w ∧
    rightNormalized (initial := initial) (realization := realization) q w =
      originalRight (initial := initial) (realization := realization) q w :=
  ⟨rfl,rfl,rfl,
    left_current_NF_is_original_A6_raw_probe_extraction (initial := initial) (realization := realization) q w,
    right_current_NF_is_original_A6_raw_probe_extraction (initial := initial) (realization := realization) q w⟩

end Current
end AASC.SMCharacterInvocation
