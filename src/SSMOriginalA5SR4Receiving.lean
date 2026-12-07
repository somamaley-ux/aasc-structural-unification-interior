import SSMOriginalConsumerAssembly
import SSMOriginalLatticeComparison

/-! Source-specific original entry -> fresh retained occurrence -> SR4 ancestry.
The original source entry and its admission precede fresh module qualification.
No fresh occurrence, retained flag, representation use or SR4 certificate is an
input. Original PSM4/SR2/SR3 output laws and A5 physical assembly admission keep
their original conditional meanings. A5 frame comparison is received through
the actual complete boundary AND status graphs, not a supplied matching square.
This unit does not assert full SR4/K1 or all promised continuation availability. -/
namespace AASC.SMOriginalA5SR4Receiving
open AASC.SMA5 AASC.SMA6 AASC.SMPreparedSource AASC.SMChargeAttachment
  AASC.SMA4Origin AASC.SMA4Retention AASC.SMOriginalAlgebraImage
  AASC.SMNativeA6Incidence AASC.SMWholeSourceReader
  AASC.SMOriginalPSM3ActionBinding AASC.SMOriginalConsumerAssembly
  AASC.SMAbelianAction AASC.SMAuthoritativeRatio
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000

variable {I : Type} {D : I} {y : OriginalYD I D}

section ActualSource
variable (d : OriginalPreparation y) {R : ResponseGraphs d.particles}
  (p : Protocol R) (J : OriginalSourceRelations (programme p d.formation))
  (m : ReceivedModule (admittedProtocol p d.formation J))
  (reader : ReaderAt m.carrier d.formation (output (admittedProtocol p d.formation J) d.formation))
  (other : OtherInputs (actualLocalAlg d p J m reader))
  (sectors : other.SectorLedger) (product : other.ProductStatus sectors)
  (coupled : other.CoupledLedger sectors)

-- Section-local term abbreviation expanded below before elaboration.
-- Section-local term abbreviation expanded below before elaboration.
-- Section-local term abbreviation expanded below before elaboration.
-- Section-local term abbreviation expanded below before elaboration.
-- Section-local term abbreviation expanded below before elaboration.
-- Section-local term abbreviation expanded below before elaboration.

variable (A : {alg : m.carrier.Algebra // other.algebraQualified alg})
  (i : ParticleIndex d.particles d.formation) (e : NativeE R i)
  (value : m.carrier.V A.val (embedSite (programme (admittedProtocol p d.formation J)) d.formation (inputSite (programme (admittedProtocol p d.formation J) d.formation) i)))
  (alpha : m.carrier.alpha A.val (embedSite (programme (admittedProtocol p d.formation J)) d.formation (inputSite (programme (admittedProtocol p d.formation J) d.formation) i)) e value)

/-- The original response and its own native alpha are retained literally. -/
def receivedResponse : NativeResponse (source (sourcePreparation d (programme (admittedProtocol p d.formation J) d.formation) (output (admittedProtocol p d.formation J) d.formation))) (((actualModuleInputs d p J m reader other)).V A.val) (((actualModuleInputs d p J m reader other)).alpha A.val) where
  index := i
  original := e
  realized := value
  realization := alpha

variable {r : LedgerRole} {q : p.AD r}
  (entry : ApplicationEntry (programme p d.formation) i e r q)
  (admission : SourceAdmission (programme p d.formation) J entry)
  (role : other.ProductRole sectors product coupled)
  (incidence : ((actualModuleInputs d p J m reader other)).productIncidence sectors product coupled A.val
    (receivedResponse d p J m reader other A i e value alpha) role)

/-- Construct the fresh product-bearing occurrence from the OLD original
entry/admission and original product incidence; no fresh w is received. -/
def receivedOccurrence : OriginalOccurrence (d := d) (programme (admittedProtocol p d.formation J) d.formation) (output (admittedProtocol p d.formation J) d.formation)
    (admittedRelations p d.formation J) (actualModuleInputs d p J m reader other) sectors product coupled A.val
    (receivedResponse d p J m reader other A i e value alpha) where
  role := r
  probe := q
  entry := admittedEntry admission
  admission := admittedEntryAdmission admission
  productRole := role
  productWitness := incidence

include entry admission role incidence in
theorem original_entry_is_retained_in_fresh_source :
    ((actualRetainedInputs d p J m reader other sectors product coupled)).retainedResponse A.val (receivedResponse d p J m reader other A i e value alpha) :=
  ⟨receivedOccurrence d p J m reader other sectors product coupled A i e value alpha
    entry admission role incidence⟩

theorem received_occurrence_keeps_original_result :
    (receivedOccurrence d p J m reader other sectors product coupled A i e value alpha
      entry admission role incidence).entry.result = entry.result := rfl

/-- A5 admission remains an ORIGINAL antecedent; reduction admission is not
silently promoted to it. The actual fresh preparation retains this assemble. -/
theorem original_A5_neutrality_on_fresh_source
    (physicalAdmission : OriginalAssemblyStanding y d.assemble) (probe : OriginalProbe y) :
    Neutral (sourceNormalizedRead (y.boundaryFamily.answerEq y.target)
      (y.boundaryFamily.read y.target)) ((sourcePreparation d (programme (admittedProtocol p d.formation J) d.formation) (output (admittedProtocol p d.formation J) d.formation))).assemble (interpretedOriginalProbe probe) :=
  bound_original_A5_neutrality y d.assemble physicalAdmission probe

variable {Z : Type} {F : OriginalResidualCarriers (sourcePreparation d (programme (admittedProtocol p d.formation J) d.formation) (output (admittedProtocol p d.formation J) d.formation)) Z}
  (V : OriginalFullV (sourcePreparation d (programme (admittedProtocol p d.formation J) d.formation) (output (admittedProtocol p d.formation J) d.formation)) Z F) (baseline : other.DefBase)
-- Section-local term abbreviation expanded below before elaboration.
-- Section-local term abbreviation expanded below before elaboration.

variable (g : OriginalQualifications (modules V (actualRetainedInputs d p J m reader other sectors product coupled)))
  (rest : OriginalChargeRest ((modules V (actualRetainedInputs d p J m reader other sectors product coupled))).chargeSite) (ratio : SourceRatioProgramme (core V (actualRetainedInputs d p J m reader other sectors product coupled) (actualCore d p J m reader other sectors product coupled V A baseline)))
  (psm4 : ((modules V (actualRetainedInputs d p J m reader other sectors product coupled))).chargeQualified (authoritativeCharge rest ratio))
  (sr2 : ∀ clause, g.SR2 clause (authoritativeProduct rest ratio psm4))
  (sr3 : ∀ clause, g.SR3 clause (projectRepresentation (modules V (actualRetainedInputs d p J m reader other sectors product coupled)) (authoritativeProduct rest ratio psm4)))

-- Section-local term abbreviation expanded below before elaboration.
-- Section-local term abbreviation expanded below before elaboration.

/-- This source-defined point is built from the original earlier output laws,
not received as a completed SR4 point or transported from another source. -/
def freshPoint : RepresentationPoint (modules V (actualRetainedInputs d p J m reader other sectors product coupled)) g := (AASC.SMAuthoritativeRatio.receivePoint ((⟨psm4, sr2, sr3⟩ : OriginalSourceQualification g rest ratio)))

/-- Actual original entry -> fresh retained/product-bearing representation use. -/
def freshUse : RepresentationUse (AASC.SMAuthoritativeRatio.receivePoint ((⟨psm4, sr2, sr3⟩ : OriginalSourceQualification g rest ratio))) where
  response := receivedResponse d p J m reader other A i e value alpha
  retained := original_entry_is_retained_in_fresh_source d p J m reader other sectors product coupled
    A i e value alpha entry admission role incidence
  productRole := role
  productWitness := incidence

theorem fresh_point_has_original_Krep_Kprod :
    AASC.SR4Ancestry.Krep g (projectCharge (AASC.SMAuthoritativeRatio.receivePoint ((⟨psm4, sr2, sr3⟩ : OriginalSourceQualification g rest ratio)))) ∧
    AASC.SR4Ancestry.Kprod g (projectCharge (AASC.SMAuthoritativeRatio.receivePoint ((⟨psm4, sr2, sr3⟩ : OriginalSourceQualification g rest ratio)))) :=
  ⟨AASC.SR4Ancestry.original_source_projection_satisfies_Krep (AASC.SMAuthoritativeRatio.receivePoint ((⟨psm4, sr2, sr3⟩ : OriginalSourceQualification g rest ratio))),
    AASC.SR4Ancestry.original_source_projection_satisfies_Kprod (AASC.SMAuthoritativeRatio.receivePoint ((⟨psm4, sr2, sr3⟩ : OriginalSourceQualification g rest ratio)))⟩

theorem fresh_point_retains_original_source_packet :
    ((AASC.SMAuthoritativeRatio.receivePoint ((⟨psm4, sr2, sr3⟩ : OriginalSourceQualification g rest ratio)))).parent.val.A = A ∧ ((AASC.SMAuthoritativeRatio.receivePoint ((⟨psm4, sr2, sr3⟩ : OriginalSourceQualification g rest ratio)))).parent.val.Z = V.sourceZ ∧
    ((AASC.SMAuthoritativeRatio.receivePoint ((⟨psm4, sr2, sr3⟩ : OriginalSourceQualification g rest ratio)))).parent.val.V = V ∧ ((AASC.SMAuthoritativeRatio.receivePoint ((⟨psm4, sr2, sr3⟩ : OriginalSourceQualification g rest ratio)))).parent.val.DefBase = baseline := ⟨rfl,rfl,rfl,rfl⟩

theorem fresh_use_is_the_computed_original_response :
    (freshUse d p J m reader other sectors product coupled A i e value alpha
      entry admission role incidence V baseline g rest ratio psm4 sr2 sr3).response.original = e := rfl

end ActualSource

section OriginalFrames
variable (d : OriginalPreparation y) {R : ResponseGraphs d.particles} (p : Protocol R)
  (s : AASC.SMLatticeComparison.OriginalStateFormation (d0 := d) R)
  (encoding : AASC.SMLatticeComparison.OriginalEncoding (programme p d.formation) s)

-- Section-local term abbreviation expanded below before elaboration.
-- Section-local term abbreviation expanded below before elaboration.

/-- The independently formed A5 frame reader and canonical617 reader compute
the SAME complete original application/status support. This comparison is
derived from original operation-level fidelity; no readback equality is input. -/
theorem canonical_reader_matches_original_A5_frame
    (i : ParticleIndex d.particles d.formation) (e : NativeE R i)
    (r : LedgerRole) (q : p.AD r) :
    (replyEq p r q).r (originalRead (programme p d.formation) (output p d.formation) i e r q)
      (AASC.SMLatticeComparison.observe (programme p d.formation) s (encoding.frame i e r q)) := by
  constructor
  · intro b
    exact ((((output p d.formation)).wholeReply i e r q).boundaryFidelity b).trans
      (encoding.boundaryFidelity i e r q b).symm
  · intro status
    exact ((((output p d.formation)).wholeReply i e r q).statusFidelity status).trans
      (encoding.statusFidelity i e r q status).symm

theorem canonical_coordinate_reads_original_A5_frame
    (Q : ChargeCoordinate (responseSource (programme p d.formation) (output p d.formation)).chargeSite)
    (i : ParticleIndex d.particles d.formation) (e : NativeE R i)
    (r : LedgerRole) (q : p.AD r) :
    Q.read (Q.Q (sourceCharge (programme p d.formation) (output p d.formation) ⟨i,e⟩)) r q =
      Quotient.mk (replyEq p r q)
        (AASC.SMLatticeComparison.observe (programme p d.formation) s (encoding.frame i e r q)) :=
  (coordinate_reply_is_original_whole_answer (programme p d.formation) (output p d.formation) Q ⟨i,e⟩ r q).trans
    (Quotient.sound (canonical_reader_matches_original_A5_frame d p s encoding i e r q))

variable (P : AASC.SMLatticeResidual.RawProgramme (AASC.SMLatticeComparison.prepared (programme p d.formation) s encoding))
  {left right : AASC.SMLatticeResidual.RawApplication P}
  (comparison : AASC.SMLatticeComparison.OriginalComparison (programme p d.formation) s encoding P left right)

/-- Heterogeneous original queries remain separate; their actual common A5
observation and BOTH encoded legs are proved at the canonical source's own Q.
No equality/qualification between the two preparations is asserted. -/
theorem canonical_coordinate_receives_original_A5_comparison
    (physicalAdmission : OriginalAssemblyStanding y d.assemble)
    (Q : ChargeCoordinate (responseSource (programme p d.formation) (output p d.formation)).chargeSite) :
    AASC.SMLatticeComparison.JointCoordinateWitness (programme p d.formation) s encoding comparison
      (Q.read (Q.Q (sourceCharge (programme p d.formation) (output p d.formation)
        ⟨AASC.SMLatticeResidual.rawOutputIndex (d := AASC.SMLatticeComparison.prepared (programme p d.formation) s encoding) (P := P) left, AASC.SMLatticeResidual.rawOutput (d := AASC.SMLatticeComparison.prepared (programme p d.formation) s encoding) (P := P) left⟩))
        comparison.role comparison.leftQuery)
      (Q.read (Q.Q (sourceCharge (programme p d.formation) (output p d.formation)
        ⟨AASC.SMLatticeResidual.rawOutputIndex (d := AASC.SMLatticeComparison.prepared (programme p d.formation) s encoding) (P := P) right, AASC.SMLatticeResidual.rawOutput (d := AASC.SMLatticeComparison.prepared (programme p d.formation) s encoding) (P := P) right⟩))
        comparison.role comparison.rightQuery) := by
  obtain ⟨global, leftSource, rightSource⟩ :=
    AASC.SMLatticeComparison.original_source_joint_witness (programme p d.formation) s encoding physicalAdmission comparison
  refine ⟨global, ?_, ?_⟩
  · exact (Quotient.sound ((((programme p d.formation)).answerEq comparison.role comparison.leftQuery).trans leftSource
      ((((programme p d.formation)).answerEq comparison.role comparison.leftQuery).symm
        (canonical_reader_matches_original_A5_frame d p s encoding (AASC.SMLatticeResidual.rawOutputIndex (d := AASC.SMLatticeComparison.prepared (programme p d.formation) s encoding) (P := P) left) (AASC.SMLatticeResidual.rawOutput (d := AASC.SMLatticeComparison.prepared (programme p d.formation) s encoding) (P := P) left) comparison.role comparison.leftQuery)))).trans
      (coordinate_reply_is_original_whole_answer (programme p d.formation) (output p d.formation) Q ⟨(AASC.SMLatticeResidual.rawOutputIndex (d := AASC.SMLatticeComparison.prepared (programme p d.formation) s encoding) (P := P) left), (AASC.SMLatticeResidual.rawOutput (d := AASC.SMLatticeComparison.prepared (programme p d.formation) s encoding) (P := P) left)⟩ comparison.role comparison.leftQuery).symm
  · exact (Quotient.sound ((((programme p d.formation)).answerEq comparison.role comparison.rightQuery).trans rightSource
      ((((programme p d.formation)).answerEq comparison.role comparison.rightQuery).symm
        (canonical_reader_matches_original_A5_frame d p s encoding (AASC.SMLatticeResidual.rawOutputIndex (d := AASC.SMLatticeComparison.prepared (programme p d.formation) s encoding) (P := P) right) (AASC.SMLatticeResidual.rawOutput (d := AASC.SMLatticeComparison.prepared (programme p d.formation) s encoding) (P := P) right) comparison.role comparison.rightQuery)))).trans
      (coordinate_reply_is_original_whole_answer (programme p d.formation) (output p d.formation) Q ⟨(AASC.SMLatticeResidual.rawOutputIndex (d := AASC.SMLatticeComparison.prepared (programme p d.formation) s encoding) (P := P) right), (AASC.SMLatticeResidual.rawOutput (d := AASC.SMLatticeComparison.prepared (programme p d.formation) s encoding) (P := P) right)⟩ comparison.role comparison.rightQuery).symm

end OriginalFrames

section JoinedReceiving
variable (d : OriginalPreparation y) {R : ResponseGraphs d.particles}
  (p : Protocol R) (J : OriginalSourceRelations (programme p d.formation))
  (m : ReceivedModule (admittedProtocol p d.formation J))
  (reader : ReaderAt m.carrier d.formation (output (admittedProtocol p d.formation J) d.formation))
  (other : OtherInputs (actualLocalAlg d p J m reader))
  (sectors : other.SectorLedger) (product : other.ProductStatus sectors)
  (coupled : other.CoupledLedger sectors)
  (A : {alg : m.carrier.Algebra // other.algebraQualified alg})
-- Section-local term abbreviation expanded below before elaboration.
-- Section-local term abbreviation expanded below before elaboration.
-- Section-local term abbreviation expanded below before elaboration.
-- Section-local term abbreviation expanded below before elaboration.
-- Section-local term abbreviation expanded below before elaboration.
variable {Z : Type} {F : OriginalResidualCarriers (sourcePreparation d (programme (admittedProtocol p d.formation J) d.formation) (output (admittedProtocol p d.formation J) d.formation)) Z}
  (V : OriginalFullV (sourcePreparation d (programme (admittedProtocol p d.formation J) d.formation) (output (admittedProtocol p d.formation J) d.formation)) Z F) (baseline : other.DefBase)
-- Section-local term abbreviation expanded below before elaboration.
-- Section-local term abbreviation expanded below before elaboration.
variable (g : OriginalQualifications (modules V (actualRetainedInputs d p J m reader other sectors product coupled)))
  (rest : OriginalChargeRest ((modules V (actualRetainedInputs d p J m reader other sectors product coupled))).chargeSite) (ratio : SourceRatioProgramme (core V (actualRetainedInputs d p J m reader other sectors product coupled) (actualCore d p J m reader other sectors product coupled V A baseline)))
  (psm4 : ((modules V (actualRetainedInputs d p J m reader other sectors product coupled))).chargeQualified (authoritativeCharge rest ratio))
  (sr2 : ∀ clause, g.SR2 clause (authoritativeProduct rest ratio psm4))
  (sr3 : ∀ clause, g.SR3 clause (projectRepresentation (modules V (actualRetainedInputs d p J m reader other sectors product coupled)) (authoritativeProduct rest ratio psm4)))
-- Section-local term abbreviation expanded below before elaboration.
variable
  (s : AASC.SMLatticeComparison.OriginalStateFormation (d0 := d) R)
  (encoding : AASC.SMLatticeComparison.OriginalEncoding (programme (admittedProtocol p d.formation J) d.formation) s)
  (raw : AASC.SMLatticeResidual.RawProgramme (AASC.SMLatticeComparison.prepared (programme (admittedProtocol p d.formation J) d.formation) s encoding))
  {left right : AASC.SMLatticeResidual.RawApplication raw}
  (comparison : AASC.SMLatticeComparison.OriginalComparison (programme (admittedProtocol p d.formation J) d.formation) s encoding raw left right)

/-- Join the original A5 comparison to the OWN coordinate of the freshly
constructed source point, together with its two original SR4 ancestry clauses.
The 583 encoded preparation supplies the original E-only comparison record;
its qualification and W_R are never transferred to this canonical source. -/
theorem fresh_point_receives_original_A5_and_SR4_ancestry
    (physicalAdmission : OriginalAssemblyStanding y d.assemble) :
    AASC.SR4Ancestry.Krep g (projectCharge (freshPoint d p J m reader other sectors product coupled A V baseline g rest ratio psm4 sr2 sr3)) ∧
    AASC.SR4Ancestry.Kprod g (projectCharge (freshPoint d p J m reader other sectors product coupled A V baseline g rest ratio psm4 sr2 sr3)) ∧
    AASC.SMLatticeComparison.JointCoordinateWitness (programme (admittedProtocol p d.formation J) d.formation) s encoding comparison
      (((freshPoint d p J m reader other sectors product coupled A V baseline g rest ratio psm4 sr2 sr3)).parent.val.C.val.Q.read
        (((freshPoint d p J m reader other sectors product coupled A V baseline g rest ratio psm4 sr2 sr3)).parent.val.C.val.Q.Q (sourceCharge (programme (admittedProtocol p d.formation J) d.formation) (output (admittedProtocol p d.formation J) d.formation)
          ⟨AASC.SMLatticeResidual.rawOutputIndex (d := AASC.SMLatticeComparison.prepared (programme (admittedProtocol p d.formation J) d.formation) s encoding) (P := raw) left, AASC.SMLatticeResidual.rawOutput (d := AASC.SMLatticeComparison.prepared (programme (admittedProtocol p d.formation J) d.formation) s encoding) (P := raw) left⟩))
        comparison.role comparison.leftQuery)
      (((freshPoint d p J m reader other sectors product coupled A V baseline g rest ratio psm4 sr2 sr3)).parent.val.C.val.Q.read
        (((freshPoint d p J m reader other sectors product coupled A V baseline g rest ratio psm4 sr2 sr3)).parent.val.C.val.Q.Q (sourceCharge (programme (admittedProtocol p d.formation J) d.formation) (output (admittedProtocol p d.formation J) d.formation)
          ⟨AASC.SMLatticeResidual.rawOutputIndex (d := AASC.SMLatticeComparison.prepared (programme (admittedProtocol p d.formation J) d.formation) s encoding) (P := raw) right, AASC.SMLatticeResidual.rawOutput (d := AASC.SMLatticeComparison.prepared (programme (admittedProtocol p d.formation J) d.formation) s encoding) (P := raw) right⟩))
        comparison.role comparison.rightQuery) :=
  ⟨AASC.SR4Ancestry.original_source_projection_satisfies_Krep (freshPoint d p J m reader other sectors product coupled A V baseline g rest ratio psm4 sr2 sr3),
    AASC.SR4Ancestry.original_source_projection_satisfies_Kprod (freshPoint d p J m reader other sectors product coupled A V baseline g rest ratio psm4 sr2 sr3),
    canonical_coordinate_receives_original_A5_comparison d (admittedProtocol p d.formation J) s encoding raw comparison
      physicalAdmission ((freshPoint d p J m reader other sectors product coupled A V baseline g rest ratio psm4 sr2 sr3)).parent.val.C.val.Q⟩

end JoinedReceiving
end AASC.SMOriginalA5SR4Receiving
