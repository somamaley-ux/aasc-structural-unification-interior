import SSMGradedGaugePhysicalHc
import SSMGenerationLinkedNeutralBasis

/-! Canonical family replacement on the existing five chiral field kinds.
Gauge, Weyl and independent-conjugate coordinates are retained literally.
No new fermion carrier or occurrence quotient is introduced. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.GradedGauge
universe u

inductive ChiralFamilyKind where
  | quark | lepton | up | down | charged
  deriving DecidableEq

def oddFamilyKind {I : Type u} : OddIndex I → ChiralFamilyKind
  | .inl (.inl _,_) => .quark
  | .inl (.inr _,_) => .lepton
  | .inr (.inl _,_) => .up
  | .inr (.inr (.inl _),_) => .down
  | .inr (.inr (.inr _),_) => .charged

def oddFamilyMember {I : Type u} : OddIndex I → I
  | .inl (.inl (i,_,_,_),_) => i
  | .inl (.inr (i,_,_),_) => i
  | .inr (.inl (i,_,_),_) => i
  | .inr (.inr (.inl (i,_,_)),_) => i
  | .inr (.inr (.inr (i,_)),_) => i

def oddFamilyReplace {I : Type u} : OddIndex I → I → OddIndex I
  | .inl (.inl (_,c,a,s),b),j => .inl (.inl (j,c,a,s),b)
  | .inl (.inr (_,a,s),b),j => .inl (.inr (j,a,s),b)
  | .inr (.inl (_,c,t),b),j => .inr (.inl (j,c,t),b)
  | .inr (.inr (.inl (_,c,t)),b),j => .inr (.inr (.inl (j,c,t)),b)
  | .inr (.inr (.inr (_,t)),b),j => .inr (.inr (.inr (j,t)),b)

/-- Right singlets are already charge-conjugate all-left fields. -/
def oddFamilyDual {I : Type u} : OddIndex I → Bool
  | .inl (_,b) => b
  | .inr (_,b) => !b

theorem odd_family_replace_member {I : Type u} (k : OddIndex I) (j : I) :
    oddFamilyMember (oddFamilyReplace k j)=j := by
  rcases k with (⟨k,b⟩|⟨k,b⟩)
  · cases k <;> rfl
  · rcases k with (k|k)
    · rfl
    · cases k <;> rfl

theorem odd_family_replace_kind {I : Type u} (k : OddIndex I) (j : I) :
    oddFamilyKind (oddFamilyReplace k j)=oddFamilyKind k := by
  rcases k with (⟨k,b⟩|⟨k,b⟩)
  · cases k <;> rfl
  · rcases k with (k|k)
    · rfl
    · cases k <;> rfl

theorem odd_family_replace_dual {I : Type u} (k : OddIndex I) (j : I) :
    oddFamilyDual (oddFamilyReplace k j)=oddFamilyDual k := by
  rcases k with (⟨k,b⟩|⟨k,b⟩)
  · cases k <;> rfl
  · rcases k with (k|k)
    · rfl
    · cases k <;> rfl

theorem odd_family_replace_replace {I : Type u} (k : OddIndex I) (i j : I) :
    oddFamilyReplace (oddFamilyReplace k i) j=oddFamilyReplace k j := by
  rcases k with (⟨k,b⟩|⟨k,b⟩)
  · cases k <;> rfl
  · rcases k with (k|k)
    · rfl
    · cases k <;> rfl

theorem odd_family_replace_self {I : Type u} (k : OddIndex I) :
    oddFamilyReplace k (oddFamilyMember k)=k := by
  rcases k with (⟨k,b⟩|⟨k,b⟩)
  · cases k <;> rfl
  · rcases k with (k|k)
    · rfl
    · cases k <;> rfl

theorem odd_family_conjugate_member {I : Type u} (k : OddIndex I) :
    oddFamilyMember (oddConjugateIndex I k)=oddFamilyMember k := by
  rcases k with (⟨k,b⟩|⟨k,b⟩)
  · cases k <;> rfl
  · rcases k with (k|k)
    · rfl
    · cases k <;> rfl

theorem odd_family_conjugate_kind {I : Type u} (k : OddIndex I) :
    oddFamilyKind (oddConjugateIndex I k)=oddFamilyKind k := by
  rcases k with (⟨k,b⟩|⟨k,b⟩)
  · cases k <;> rfl
  · rcases k with (k|k)
    · rfl
    · cases k <;> rfl

theorem odd_family_conjugate_dual {I : Type u} (k : OddIndex I) :
    oddFamilyDual (oddConjugateIndex I k)=!oddFamilyDual k := by
  rcases k with (⟨k,b⟩|⟨k,b⟩) <;> cases b <;> rfl

theorem odd_family_conjugate_replace {I : Type u} (k : OddIndex I) (j : I) :
    oddFamilyReplace (oddConjugateIndex I k) j=oddConjugateIndex I (oddFamilyReplace k j) := by
  rcases k with (⟨k,b⟩|⟨k,b⟩)
  · cases k <;> rfl
  · rcases k with (k|k)
    · rfl
    · cases k <;> rfl

variable (I : Type u) [Fintype I] [DecidableEq I]

def familyBasisUnitary (F : GenerationPacket.OriginalFamilyBasis I) :
    ChiralFamilyKind → unitary (Matrix I I ℂ)
  | .quark => F.quarkLeft
  | .lepton => F.leptonLeft
  | .up => F.upRight
  | .down => F.downRight
  | .charged => F.chargedRight

def oddFamilyUnitary (F : GenerationPacket.OriginalFamilyBasis I) (k : OddIndex I) :
    unitary (Matrix I I ℂ) :=
  if oddFamilyDual k then GenerationPacket.dualBasisUnitary (familyBasisUnitary I F (oddFamilyKind k))
    else familyBasisUnitary I F (oddFamilyKind k)

theorem odd_family_replace_unitary (F : GenerationPacket.OriginalFamilyBasis I) (k : OddIndex I) (j : I) :
    oddFamilyUnitary I F (oddFamilyReplace k j)=oddFamilyUnitary I F k := by
  simp only [oddFamilyUnitary,odd_family_replace_dual,odd_family_replace_kind]

end AASCKleinGordon.StructuralSM.GradedGauge
