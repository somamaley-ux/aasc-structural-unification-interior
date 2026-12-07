import SSMRetainedPreparedSource
import SSMRetainedSourceObservations
import KernelReference.ObjecthoodNecessity

/-! Forward reception of the actual whole mixed-source question grammar.
Every finite mixed word, every retained old/native/metric/law question and its
actual partial domain is included. The profile and its continuation action are
computed; no source-completeness, standing or admission field is received.
This is a specified source regime, not an assertion that the corpus has proved
its identification with every physical RPI/A1--A6/PSM/SR original interface. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace SSMOriginalReceivingWholeContexts
open AASCKleinGordon AASCSemanticExhaustion KGQuantum W9 TopologicalSpace
open AASCKleinGordon.StructuralSM
open AASCKleinGordon.CanonicalLicensing.SRIntegration
open AASCKleinGordon.OperationalSR
open AASCKleinGordon.StructuralSM.RetainedSource
open AASC.KernelReference AASC.Instances.KernelPaper.Manuscript
attribute [local instance] Classical.propDecidable

variable (a : Parameters) (s : ℝ) (Ω : Opens CoordinatePoint) (n : ℕ)
variable (I : Type) [Fintype I]

abbrev Word := List (SourceOperation Ω n)
abbrev Question := SourceContext Ω n I
abbrev Value (question : Question Ω n I) :=
  Option (SourceContextValue a s Ω n I question)

theorem append_nil (h : MixedHistory a s Ω n I) :
    appendHistory a s Ω n I h [] = h := by
  cases h
  simp [appendHistory]

theorem append_assoc (h : MixedHistory a s Ω n I) (u v : Word Ω n) :
    appendHistory a s Ω n I (appendHistory a s Ω n I h u) v =
      appendHistory a s Ω n I h (u ++ v) := by
  cases h
  simp [appendHistory, List.append_assoc]

structure ContextProfile where
  qualification : Word Ω n → Prop
  firstFailure : Word Ω n → Option Nat
  observations : Word Ω n → (question : Question Ω n I) → Value a s Ω n I question

def profile (law : AASCKleinGordon.StructuralSM.LocalLaw.LocalLawParameters)
    (h : MixedHistory a s Ω n I) : ContextProfile a s Ω n I where
  qualification := fun word => historyGate a s Ω n I (appendHistory a s Ω n I h word)
  firstFailure := fun word => historyFirstFailure a s Ω n I (appendHistory a s Ω n I h word)
  observations := fun word question =>
    (runWord a s Ω n I (h.program ++ word) h.original).map
      (fun endpoint => completeObserve a s Ω n I law endpoint question)

def shiftProfile (word : Word Ω n) (p : ContextProfile a s Ω n I) :
    ContextProfile a s Ω n I where
  qualification := fun extra => p.qualification (word ++ extra)
  firstFailure := fun extra => p.firstFailure (word ++ extra)
  observations := fun extra => p.observations (word ++ extra)

theorem actual_profile_continuation
    (law : AASCKleinGordon.StructuralSM.LocalLaw.LocalLawParameters)
    (h : MixedHistory a s Ω n I) (word : Word Ω n) :
    profile a s Ω n I law (appendHistory a s Ω n I h word) =
      shiftProfile a s Ω n I word (profile a s Ω n I law h) := by
  cases h
  simp only [profile, shiftProfile, appendHistory, List.append_assoc]

def profileSetoid (law : AASCKleinGordon.StructuralSM.LocalLaw.LocalLawParameters) :
    Setoid (MixedHistory a s Ω n I) := Setoid.ker (profile a s Ω n I law)

def continueProfile (law : AASCKleinGordon.StructuralSM.LocalLaw.LocalLawParameters)
    (word : Word Ω n) : Quotient (profileSetoid a s Ω n I law) →
      Quotient (profileSetoid a s Ω n I law) :=
  Quotient.map (fun h => appendHistory a s Ω n I h word) (by
    intro h k same
    change profile a s Ω n I law _ = profile a s Ω n I law _
    rw [actual_profile_continuation, actual_profile_continuation]
    exact congrArg (shiftProfile a s Ω n I word) same)

theorem quotient_continuation_identity
    (law : AASCKleinGordon.StructuralSM.LocalLaw.LocalLawParameters)
    (p : Quotient (profileSetoid a s Ω n I law)) :
    continueProfile a s Ω n I law [] p = p := by
  induction p using Quotient.inductionOn with
  | _ h => change Quotient.mk _ (appendHistory a s Ω n I h []) = Quotient.mk _ h
           rw [append_nil]

theorem quotient_continuation_composition
    (law : AASCKleinGordon.StructuralSM.LocalLaw.LocalLawParameters)
    (u v : Word Ω n) (p : Quotient (profileSetoid a s Ω n I law)) :
    continueProfile a s Ω n I law v (continueProfile a s Ω n I law u p) =
      continueProfile a s Ω n I law (u ++ v) p := by
  induction p using Quotient.inductionOn with
  | _ h => change Quotient.mk _ (appendHistory a s Ω n I (appendHistory a s Ω n I h u) v) =
             Quotient.mk _ (appendHistory a s Ω n I h (u ++ v))
           rw [append_assoc]

def useResult (h : MixedHistory a s Ω n I) (word : Word Ω n) : Option Unit :=
  if historyGate a s Ω n I (appendHistory a s Ω n I h word) then some () else none

def useIncidence : IncidenceNecessity.Incidence
    (MixedHistory a s Ω n I) (Word Ω n) (fun _ => Unit) :=
  fun h word result => useResult a s Ω n I h word = some result

theorem actual_qualification_iff (h : MixedHistory a s Ω n I) (word : Word Ω n) :
    IncidenceNecessity.Qualified (useIncidence a s Ω n I) h word ↔
      historyGate a s Ω n I (appendHistory a s Ω n I h word) := by
  simp only [IncidenceNecessity.Qualified, useIncidence, useResult]
  by_cases positive : historyGate a s Ω n I (appendHistory a s Ω n I h word)
  · simp [positive]
  · simp [positive]

theorem actual_public_standing_iff (h : MixedHistory a s Ω n I) (word : Word Ω n) :
    (ObjecthoodNecessity.canonicalRegime (useIncidence a s Ω n I)).Standing (h, word) ↔
      historyGate a s Ω n I (appendHistory a s Ω n I h word) :=
  (ObjecthoodNecessity.canonical_standing_iff_original_qualification _ h word).trans
    (actual_qualification_iff a s Ω n I h word)

theorem actual_mixed_failure_is_irreversible (h : MixedHistory a s Ω n I)
    (index : Nat) (failed : historyFirstFailure a s Ω n I h = some index)
    (word : Word Ω n) :
    historyFirstFailure a s Ω n I (appendHistory a s Ω n I h word) = some index ∧
      ¬IncidenceNecessity.Qualified (useIncidence a s Ω n I) h word := by
  have retained := mixed_original_failure_never_repaired a s Ω n I h index failed word
  exact ⟨retained.1, fun qualified => retained.2
    ((actual_qualification_iff a s Ω n I h word).mp qualified)⟩

theorem prepared_whole_source_constructs_public_kernel (Y : ChargedSM.YukawaParameters I) :
    DerivedKernelRoles (ObjecthoodNecessity.canonicalRegime (useIncidence a s Ω n I)) ∧
      (ObjecthoodNecessity.canonicalRegime (useIncidence a s Ω n I)).Standing
        (preparedMixedHistory a s Ω n I Y, ([] : Word Ω n)) := by
  have positive := prepared_mixed_history_gate a s Ω n I Y
  have qualified : IncidenceNecessity.Qualified (useIncidence a s Ω n I)
      (preparedMixedHistory a s Ω n I Y) [] := by
    rw [actual_qualification_iff, append_nil]
    exact positive
  have kernel := ObjecthoodNecessity.original_incidence_constructs_kernel
    (useIncidence a s Ω n I)
    ⟨preparedMixedHistory a s Ω n I Y, [], qualified.choose, qualified.choose_spec⟩
  exact ⟨kernel.1, (actual_public_standing_iff a s Ω n I _ []).mpr (by
    rw [append_nil]; exact positive)⟩

end SSMOriginalReceivingWholeContexts
