import Mathlib.Algebra.Group.Action.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic

/-! A constructive source-image normal form for WHOLE presented data.
The physical packet `X` is retained in full. A presentation consists of its
actual transformed value and its frame. Normalization is evaluated before any
branch, role, residue, eligibility or assignment is introduced.

This proves the missing reflection/lifting mechanism for this actual action
source. It does not identify an arbitrary source Q03 relation with this one,
classify arbitrary physical `X`-orbits, or discharge all54 source theorems. -/
noncomputable section
set_option autoImplicit false
namespace AASCKleinGordon.StructuralSM.SourceQualified
universe u v w
variable {G : Type u} [Group G] {X : Type v} [MulAction G X]

abbrev Presented (G : Type u) (X : Type v) := X × G

def change (h : G) (p : Presented G X) : Presented G X :=
  (h • p.1, h * p.2)

def normalize (p : Presented G X) : X := p.2⁻¹ • p.1

def present (x : X) (g : G) : Presented G X := (g • x, g)

@[simp] theorem normalize_present (x : X) (g : G) : normalize (present x g) = x := by
  simp [normalize, present]

@[simp] theorem present_normalize (p : Presented G X) : present (normalize p) p.2 = p := by
  rcases p with ⟨x, g⟩
  simp [normalize, present]

@[simp] theorem change_one (p : Presented G X) : change (1 : G) p = p := by
  simp [change]

theorem change_mul (g h : G) (p : Presented G X) :
    change (g * h) p = change g (change h p) := by
  simp [change, mul_smul, mul_assoc]

@[simp] theorem normalize_change (g : G) (p : Presented G X) :
    normalize (change g p) = normalize p := by
  simp [normalize, change, mul_smul]

def comparison (p q : Presented G X) : G := q.2 * p.2⁻¹

theorem comparison_lifts (p q : Presented G X) (h : normalize p = normalize q) :
    change (comparison p q) p = q := by
  apply Prod.ext
  · change (q.2 * p.2⁻¹) • p.1 = q.1
    calc
      _ = q.2 • (p.2⁻¹ • p.1) := mul_smul _ _ _
      _ = q.2 • (q.2⁻¹ • q.1) := congrArg (fun x => q.2 • x) h
      _ = q.1 := by simp
  · simp [change, comparison, mul_assoc]

def PresentationOrbit (p q : Presented G X) : Prop := ∃ g : G, change g p = q

theorem orbit_iff_full_source_equal (p q : Presented G X) :
    PresentationOrbit p q ↔ normalize p = normalize q := by
  constructor
  · rintro ⟨g, rfl⟩
    exact (normalize_change g p).symm
  · intro h
    exact ⟨comparison p q, comparison_lifts p q h⟩

def sourceSetoid : Setoid (Presented G X) := Setoid.ker normalize

abbrev SourceClass (G : Type u) [Group G] (X : Type v) [MulAction G X] :=
  Quotient (sourceSetoid (G := G) (X := X))

def classSource : SourceClass G X → X :=
  Quotient.lift normalize (fun _ _ h => h)

@[simp] theorem classSource_mk (p : Presented G X) :
    classSource (Quotient.mk _ p) = normalize p := rfl

def sourceClassEquiv : SourceClass G X ≃ X where
  toFun := classSource
  invFun x := Quotient.mk _ (present x (1 : G))
  left_inv q := by
    induction q using Quotient.inductionOn with
    | _ p =>
      apply Quotient.sound
      change normalize (present (normalize p) (1 : G)) = normalize p
      simp
  right_inv x := by simp

theorem source_projection_orbit_reflection (p q : Presented G X)
    (h : classSource (Quotient.mk _ p) = classSource (Quotient.mk _ q)) :
    PresentationOrbit p q := (orbit_iff_full_source_equal p q).mpr h

theorem every_full_source_packet_lifts (x : X) :
    ∃ p : Presented G X, normalize p = x := ⟨present x 1, by simp⟩

def readSource {Y : Type w} (read : X → Y) (p : Presented G X) : Y := read (normalize p)

theorem every_source_reader_preserved {Y : Type w} (read : X → Y)
    (g : G) (p : Presented G X) : readSource read (change g p) = readSource read p := by
  simp [readSource]

end AASCKleinGordon.StructuralSM.SourceQualified
