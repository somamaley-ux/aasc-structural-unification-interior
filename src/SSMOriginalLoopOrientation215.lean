import SSMOriginalLicensedLoop214

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace AASC.SMOriginalLoopOrientation215

open AASCKleinGordon.StructuralSM.GenerationPacket
open AASCKleinGordon.StructuralSM.PreformedLaw
open AASC.SMOriginalNetworkCoverage AASC.SMOriginalNeutralContextTransport
open AASC.SMOriginalNeutralMixedHistory AASC.SMOriginalNeutralReceipt
open AASC.SMOriginalNeutralSourceInputs AASC.SMOriginalNeutralComparison
open AASC.SMOriginalLicensedLoop214 AASC.SMA5

variable {I : Type} [Fintype I] [DecidableEq I]
variable (z : EdgePhases I) (p : OriginalFamilyParameters)

theorem original_loop_reversal {r s t : CandN z p}
    (rs : r ≠ s) (st : s ≠ t) (tr : t ≠ r) :
    loopValue z p r t s = star (loopValue z p r s t) := by
  rw [loop_phase_actual z p tr.symm st.symm rs.symm, loop_phase_actual z p rs st tr]
  unfold trianglePhase
  rw [z.reversal (rootIndex z p t) (rootIndex z p r),
    z.reversal (rootIndex z p s) (rootIndex z p t),
    z.reversal (rootIndex z p r) (rootIndex z p s)]
  simp only [StarMul.star_mul, mul_assoc]

theorem original_loop_reversal_eq_iff_real {r s t : CandN z p}
    (rs : r ≠ s) (st : s ≠ t) (tr : t ≠ r) :
    loopValue z p r t s = loopValue z p r s t ↔ (loopValue z p r s t).im = 0 := by
  rw [original_loop_reversal z p rs st tr]
  constructor
  · intro h
    have hi := congrArg Complex.im h
    simp only [Complex.star_def, Complex.conj_im] at hi
    linarith only [hi]
  · intro h
    apply Complex.ext
    · simp only [Complex.star_def, Complex.conj_re]
    · simp only [Complex.star_def, Complex.conj_im, h, neg_zero]

variable {U : Type} {D : U} {y : OriginalYD U D} {owner : y.a1.Presentation y.target}
variable {entry : SourceEntry y owner} {formed : entry.CopyDomain I z p} {E : ℝ}

/-- The input fibre keeps the exact original finite copy and occupied roots.
Distinctness is the gate of the original required triangle. -/
structure OccupiedTriangle where
  anchor : AASC.SMOriginalNeutralSourceInputs.OccN entry z p formed E
  second : AASC.SMOriginalNeutralSourceInputs.OccN entry z p formed E
  third : AASC.SMOriginalNeutralSourceInputs.OccN entry z p formed E
  anchorSecond : anchor.val ≠ second.val
  secondThird : second.val ≠ third.val
  thirdAnchor : third.val ≠ anchor.val

def swapTriangle (q : OccupiedTriangle z p (entry := entry) (formed := formed) (E := E)) :
    OccupiedTriangle z p (entry := entry) (formed := formed) (E := E) :=
  ⟨q.anchor, q.third, q.second, q.thirdAnchor.symm, q.secondThird.symm, q.anchorSecond.symm⟩

/-- Delete only the ordering of the other two roots. The anchor and the
source parameters are retained. -/
def withoutOrientation (q : OccupiedTriangle z p (entry := entry) (formed := formed) (E := E)) :
    CandN z p × Finset (CandN z p) := by
  classical
  exact (q.anchor.val, {q.second.val, q.third.val})

def triangleReply (q : OccupiedTriangle z p (entry := entry) (formed := formed) (E := E)) :
    ProgramResult (sourceInventory z p) .family :=
  evaluateProgram (sourceInventory z p) (out := SourceSort.family)
    (loopProgram z p q.anchor.val q.second.val q.third.val) ()

theorem both_triangle_orders_are_licensed
    (q : OccupiedTriangle z p (entry := entry) (formed := formed) (E := E)) :
    Nonempty (programAuthority (sourceInventory z p)
      (sourcePermission z p (permissions entry.inherited z p) (primitiveLicence entry.inherited z p))
      (loopProgram z p q.anchor.val q.second.val q.third.val) ()) ∧
    Nonempty (programAuthority (sourceInventory z p)
      (sourcePermission z p (permissions entry.inherited z p) (primitiveLicence entry.inherited z p))
      (loopProgram z p q.anchor.val q.third.val q.second.val) ()) :=
  ⟨⟨issuedLoopAuthority z p entry formed q.anchor.val q.second.val q.third.val
    q.anchorSecond q.secondThird q.thirdAnchor⟩,
   ⟨issuedLoopAuthority z p entry formed q.anchor.val q.third.val q.second.val
    q.thirdAnchor.symm q.secondThird.symm q.anchorSecond.symm⟩⟩

theorem triangle_attained_reply_retains_orientation
    (q : OccupiedTriangle z p (entry := entry) (formed := formed) (E := E)) :
    triangleReply z p (swapTriangle z p q) = triangleReply z p q ↔
      (loopValue z p q.anchor.val q.second.val q.third.val).im = 0 := by
  change evaluateProgram (sourceInventory z p) (out := SourceSort.family)
    (loopProgram z p q.anchor.val q.third.val q.second.val) () =
    evaluateProgram (sourceInventory z p) (out := SourceSort.family)
      (loopProgram z p q.anchor.val q.second.val q.third.val) () ↔ _
  rw [loop_program_value z p q.anchor.val q.third.val q.second.val,
      loop_program_value z p q.anchor.val q.second.val q.third.val]
  constructor
  · intro h
    have hvalue := Sum.inr.inj h
    exact (original_loop_reversal_eq_iff_real z p q.anchorSecond q.secondThird q.thirdAnchor).mp
      (FamilyValue.scalar.inj hvalue)
  · intro h
    rw [(original_loop_reversal_eq_iff_real z p q.anchorSecond q.secondThird q.thirdAnchor).mpr h]

/-- On a fixed live receipt, the orientation-erased attained image cannot
reconstruct the full native result of the source-issued triangle. -/
theorem live_triangle_no_repair_after_orientation_deletion (receipt : Receipt entry z p formed E) :
    ¬ ∃ F : Set.range (withoutOrientation z p (entry := entry) (formed := formed) (E := E)) →
        ProgramResult (sourceInventory z p) .family,
      ∀ q, F ⟨withoutOrientation z p q, Set.mem_range_self q⟩ = triangleReply z p q := by
  rw [image_factorization_iff]
  intro factors
  obtain ⟨r, s, t, rs, st, tr, _, _, live⟩ := occupied_live_loop_has_issued_program z p entry formed receipt
  let q : OccupiedTriangle z p (entry := entry) (formed := formed) (E := E) := ⟨r, s, t, rs, st, tr⟩
  have same : withoutOrientation z p (swapTriangle z p q) = withoutOrientation z p q := by
    classical
    unfold withoutOrientation swapTriangle
    congr 1
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact or_comm
  exact live ((triangle_attained_reply_retains_orientation z p q).mp (factors _ _ same))

end AASC.SMOriginalLoopOrientation215

#check AASC.SMOriginalLoopOrientation215.original_loop_reversal
#print axioms AASC.SMOriginalLoopOrientation215.original_loop_reversal
#check AASC.SMOriginalLoopOrientation215.original_loop_reversal_eq_iff_real
#print axioms AASC.SMOriginalLoopOrientation215.original_loop_reversal_eq_iff_real
#check AASC.SMOriginalLoopOrientation215.withoutOrientation
#print axioms AASC.SMOriginalLoopOrientation215.withoutOrientation
#check AASC.SMOriginalLoopOrientation215.triangleReply
#print axioms AASC.SMOriginalLoopOrientation215.triangleReply
#check AASC.SMOriginalLoopOrientation215.both_triangle_orders_are_licensed
#print axioms AASC.SMOriginalLoopOrientation215.both_triangle_orders_are_licensed
#check AASC.SMOriginalLoopOrientation215.triangle_attained_reply_retains_orientation
#print axioms AASC.SMOriginalLoopOrientation215.triangle_attained_reply_retains_orientation
#check AASC.SMOriginalLoopOrientation215.live_triangle_no_repair_after_orientation_deletion
#print axioms AASC.SMOriginalLoopOrientation215.live_triangle_no_repair_after_orientation_deletion
