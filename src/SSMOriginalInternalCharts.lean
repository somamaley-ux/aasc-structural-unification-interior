import SSMOriginalDirectGraft

/-!
CSP-S Lemma2.2 and Theorem2.5 (preferred pp7–9), CSP-R Lemma3.4 and
Theorem3.5 (preferred pp10–11): change the coordinates of an ORIGINAL
internal interface, transporting BOTH incident maps and the entire domain.

The source's pre-result admitted chart applications are original conditional
inputs. Their type name grants no source authority. Every handoff below is the
UNCHANGED original dependent graph, including its input/domain/execution
arguments and Type-valued witnesses. It is not replaced by endpoint equality.
The evaluator and the receiving maps are constructed. No comparison square,
finished response equation, output selector or inverse quotient is an input.
This covers internal invertible coordinates on the original linear context
tree; physical port changes, compression and full DAG coverage are separate.
-/
namespace AASC.SMOriginalInternalCharts
open AASC.SMA5 AASC.SMA6 AASC.SMPreparedSource AASC.SMChargeAttachment
  AASC.SMA4Origin AASC.SMWholeSourceReader AASC.SMOriginalNativeSourceBinding
  AASC.SMOriginalProbeFactory AASC.SMOriginalContextAttachment AASC.SMA4Retention
  AASC.SMOriginalNeutralRequest AASC.SMOriginalNeutralQueryInventory
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {I : Type} {D : I} {y : OriginalYD I D} {k : OriginalParticleInputs y}
  {o : OriginalOwner (k := k)} {c : OriginalComposition o}

/-- Actual internal edges of the original declaration tree; atoms require no
unused chart witness. An output edge retains its exact original declaration. -/
def InternalEdge : {code : Code o} → Formed o c code → Type
  | _, .atom _ => Empty
  | _, .output _ _ tail _ => Sum Unit (InternalEdge tail)

/-- Raw ORIGINAL source-licensed chart applications at these edges. `Chart`
is the source application/authority fibre, not a Boolean admission classifier.
Its meaning and the existence of members remain original conditional data. -/
structure JoinPresentations {code : Code o} (formed : Formed o c code) where
  Chart : InternalEdge formed → Type
  coordinate : ∀ {edge}, Chart edge → (SourceFrame o.native ≃ SourceFrame o.native)

def tailPresentations {code : Code o} (op : Operation o) (tail : Formed o c code)
    (declaration : c.Declaration op code)
    (p : JoinPresentations (.output op code tail declaration)) : JoinPresentations tail where
  Chart edge := p.Chart (.inr edge)
  coordinate := p.coordinate

def tailCharts {code : Code o} (op : Operation o) (tail : Formed o c code)
    (declaration : c.Declaration op code)
    (p : JoinPresentations (.output op code tail declaration))
    (charts : ∀ edge, p.Chart edge) :
    ∀ edge, (tailPresentations op tail declaration p).Chart edge :=
  fun edge => charts (.inr edge)

/-- The original native evaluator, with the actual internal coordinate used by
BOTH incident legs. The intrinsic input to the tail is still `v coordinate`.
Original domain, action, authority and persistence are retained literally. -/
def ChartedHistory : {code : Code o} → (formed : Formed o c code) →
    (p : JoinPresentations formed) → (∀ edge, p.Chart edge) →
    SourceFrame o.native → SourceFrame o.native → Type
  | _, .atom a, _, _, input, final => History o c (.atom a) input final
  | _, .output op _next tail declaration, p, charts, input, final =>
      Σ domain : OperationDomain o op input,
        Σ execution : OperationExecution o domain,
          Σ coordinate : SourceFrame o.native,
            c.handoff declaration input domain execution
              (p.coordinate (charts (.inl ())) coordinate) ×
              ChartedHistory tail (tailPresentations op tail declaration p)
                (tailCharts op tail declaration p charts)
                (p.coordinate (charts (.inl ())) coordinate) final

/-- Candidate extraction receipts stay at their ACTUAL original prefix input;
the chart does not move them to an unrelated frame or drop an empty fibre. -/
def ChartedSourceHistory : {code : Code o} → (formed : Formed o c code) →
    (p : JoinPresentations formed) → (∀ edge, p.Chart edge) →
    StepData formed → SourceFrame o.native → SourceFrame o.native → Type
  | _, .atom a, _, _, steps, input, final => SourceHistory (.atom a) steps input final
  | _, .output op _next tail declaration, p, charts, steps, input, final =>
      Σ domain : OperationDomain o op input,
        Σ execution : OperationExecution o domain,
          steps (.inl ()) input domain execution ×
            Σ coordinate : SourceFrame o.native,
              c.handoff declaration input domain execution
                (p.coordinate (charts (.inl ())) coordinate) ×
                ChartedSourceHistory tail (tailPresentations op tail declaration p)
                  (tailCharts op tail declaration p charts)
                  (tailSteps op tail declaration steps)
                  (p.coordinate (charts (.inl ())) coordinate) final

/-- Compute forward and reverse reception at EVERY actual original join.
The inverse uses the supplied invertible chart, never a quotient preimage. -/
def nativeHistoryEquiv : {code : Code o} → (formed : Formed o c code) →
    (p : JoinPresentations formed) → (charts : ∀ edge, p.Chart edge) →
    (input final : SourceFrame o.native) →
    ChartedHistory formed p charts input final ≃ History o c formed input final
  | _, .atom _, _, _, _, _ => Equiv.refl _
  | _, .output op _next tail declaration, p, charts, input, final =>
      Equiv.sigmaCongrRight fun domain =>
        Equiv.sigmaCongrRight fun execution =>
          (Equiv.sigmaCongrRight fun coordinate =>
            Equiv.prodCongr (Equiv.refl _)
              (nativeHistoryEquiv tail (tailPresentations op tail declaration p)
                (tailCharts op tail declaration p charts)
                (p.coordinate (charts (.inl ())) coordinate) final)).trans
            (Equiv.sigmaCongrLeft
              (β := fun nextInput : SourceFrame o.native =>
                c.handoff declaration input domain execution nextInput ×
                  History o c tail nextInput final)
              (p.coordinate (charts (.inl ()))))

def sourceHistoryEquiv : {code : Code o} → (formed : Formed o c code) →
    (p : JoinPresentations formed) → (charts : ∀ edge, p.Chart edge) →
    (steps : StepData formed) → (input final : SourceFrame o.native) →
    ChartedSourceHistory formed p charts steps input final ≃
      SourceHistory formed steps input final
  | _, .atom _, _, _, _, _, _ => Equiv.refl _
  | _, .output op _next tail declaration, p, charts, steps, input, final =>
      Equiv.sigmaCongrRight fun domain =>
        Equiv.sigmaCongrRight fun execution =>
          Equiv.prodCongr (Equiv.refl _) <|
            (Equiv.sigmaCongrRight fun coordinate =>
              Equiv.prodCongr (Equiv.refl _)
                (sourceHistoryEquiv tail (tailPresentations op tail declaration p)
                  (tailCharts op tail declaration p charts)
                  (tailSteps op tail declaration steps)
                  (p.coordinate (charts (.inl ())) coordinate) final)).trans
              (Equiv.sigmaCongrLeft
                (β := fun nextInput : SourceFrame o.native =>
                  c.handoff declaration input domain execution nextInput ×
                    SourceHistory tail (tailSteps op tail declaration steps) nextInput final)
                (p.coordinate (charts (.inl ()))))

/-- Independently evaluated original terminal readout; it is not defined by
the desired comparison equation or by applying `sourceHistoryEquiv`. -/
def chartedSourceAnswer : {code : Code o} → (formed : Formed o c code) →
    (p : JoinPresentations formed) → (charts : ∀ edge, p.Chart edge) →
    (steps : StepData formed) → {input final : SourceFrame o.native} →
    ChartedSourceHistory formed p charts steps input final → Answer o c formed
  | _, .atom a, _, _, steps, _, _, history => sourceAnswer (.atom a) steps history
  | _, .output op _next tail declaration, p, charts, steps, _, _, history =>
      chartedSourceAnswer tail (tailPresentations op tail declaration p)
        (tailCharts op tail declaration p charts) (tailSteps op tail declaration steps)
        history.2.2.2.2.2

theorem charted_source_answer_exact {code : Code o} (formed : Formed o c code)
    (p : JoinPresentations formed) (charts : ∀ edge, p.Chart edge)
    (steps : StepData formed) {input final : SourceFrame o.native}
    (history : ChartedSourceHistory formed p charts steps input final) :
    chartedSourceAnswer formed p charts steps history =
      sourceAnswer formed steps (sourceHistoryEquiv formed p charts steps input final history) := by
  induction formed generalizing input final with
  | atom => rfl
  | output op next tail declaration ih =>
      exact ih (tailPresentations op tail declaration p)
        (tailCharts op tail declaration p charts) (tailSteps op tail declaration steps)
        history.2.2.2.2.2

section SameOriginalQuestion
variable {L : PSM1Operand y} {ports : OriginalPorts o}
  (decls : OriginalDeclarations ports c) (src : OriginalSource L o ports)
  (graphs : OriginalPrimitiveGraphs decls src) (tests : OriginalDomainTests decls src)
  (q : Question decls src)
  (p : JoinPresentations (actualRequest (inventory decls src graphs tests) q).formed)
  (charts : ∀ edge, p.Chart edge)

/-- Literal SAME711 source instance, whole declaration, input, marked/Plug,
interface and candidateSteps. No replacement point or qualification transfer. -/
def originalChartedHistory (final : SourceFrame o.native) : Type :=
  ChartedSourceHistory (actualRequest (inventory decls src graphs tests) q).formed
    p charts (candidateSteps (inventory decls src graphs tests) q)
    (actualRequest (inventory decls src graphs tests) q).input final

def originalHistoryReadback (final : SourceFrame o.native) :
    originalChartedHistory decls src graphs tests q p charts final ≃
      RestrictedHistory (inventory decls src graphs tests) q final :=
  sourceHistoryEquiv (actualRequest (inventory decls src graphs tests) q).formed
    p charts (candidateSteps (inventory decls src graphs tests) q)
    (actualRequest (inventory decls src graphs tests) q).input final

def originalChartedBoundary
    (answer : Answer o c (actualRequest (inventory decls src graphs tests) q).formed) : Prop :=
  Nonempty (Σ final : SourceFrame o.native,
    Σ history : originalChartedHistory decls src graphs tests q p charts final,
      PLift (chartedSourceAnswer (actualRequest (inventory decls src graphs tests) q).formed
        p charts (candidateSteps (inventory decls src graphs tests) q) history = answer))

/-- Exact support of the retained partial HISTORY; not a pre-use admission,
activity, standing or failed-law classifier. All guard/extraction witnesses stay. -/
theorem original_charted_history_support_exact :
    Nonempty (Σ final : SourceFrame o.native,
      originalChartedHistory decls src graphs tests q p charts final) ↔
    Nonempty (Σ final : SourceFrame o.native,
      RestrictedHistory (inventory decls src graphs tests) q final) := by
  constructor
  · rintro ⟨⟨final,history⟩⟩
    exact ⟨⟨final,originalHistoryReadback decls src graphs tests q p charts final history⟩⟩
  · rintro ⟨⟨final,history⟩⟩
    exact ⟨⟨final,(originalHistoryReadback decls src graphs tests q p charts final).symm history⟩⟩

/-- Full original answer-family equality at the SAMEq, derived by the actual
recursive readback. Original recorded statuses/diagnostics on q remain literal
and independent; no new classification is obtained from this history theorem. -/
theorem original_charted_boundary_exact
    (answer : Answer o c (actualRequest (inventory decls src graphs tests) q).formed) :
    originalChartedBoundary decls src graphs tests q p charts answer ↔
      restrictedBoundary (inventory decls src graphs tests) q answer := by
  constructor
  · rintro ⟨⟨final,history,⟨same⟩⟩⟩
    refine ⟨⟨final,originalHistoryReadback decls src graphs tests q p charts final history,?_⟩⟩
    exact ⟨(charted_source_answer_exact _ p charts _ history).symm.trans same⟩
  · rintro ⟨⟨final,history,⟨same⟩⟩⟩
    let other := (originalHistoryReadback decls src graphs tests q p charts final).symm history
    refine ⟨⟨final,other,?_⟩⟩
    have readback := charted_source_answer_exact _ p charts
      (candidateSteps (inventory decls src graphs tests) q) other
    have restored : sourceHistoryEquiv
        (actualRequest (inventory decls src graphs tests) q).formed p charts
        (candidateSteps (inventory decls src graphs tests) q)
        (actualRequest (inventory decls src graphs tests) q).input final other = history :=
      (originalHistoryReadback decls src graphs tests q p charts final).apply_symm_apply history
    rw [restored] at readback
    exact ⟨readback.trans same⟩

end SameOriginalQuestion
end AASC.SMOriginalInternalCharts
