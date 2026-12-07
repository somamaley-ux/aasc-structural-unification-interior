import SSMOriginalMixedPort

/-! CSP-S Def2.4/Th2.5 and CSP-R Lem3.4: recursively computed source-image
networks. Each graft passes its computed intermediate coordinate literally to
the next vertex; shared branches receive one input and a source-owned Joint.
All original Type-valued receipts remain in the exact coordinate domain.
The output square is derived by recursion, not supplied as a finished field.
Original primitive/joint/presentation authority is received. This is not full
original-inventory coverage, greatest observational congruence, a single-output
quotient of a relational mechanism, PSM6 RedRep, Mraw, or Stage5A closure.
Three recursor-based definitions are noncomputable because this Lean backend
does not generate code for that recursor. Their kernel terms and case
computations remain explicit; no choice or new axiom is supplied by the annotation.
No generated runtime execution of those three definitions is certified. -/
namespace AASC.SMOriginalContextNetwork
open AASC.SMA5 AASC.SMA6 AASC.SMPreparedSource AASC.SMChargeAttachment
  AASC.SMA4Origin AASC.SMA4Retention AASC.SMOriginalAlgebraImage
  AASC.SMNativeA6Incidence AASC.SMWholeSourceReader AASC.SMOperationDiagnostics
  AASC.SMOriginalSequentialContext AASC.SMOriginalMixedPort
set_option autoImplicit false
set_option maxHeartbeats 1500000

inductive Shape (B : Type) where
  | leaf : B → Shape B
  | pair : Shape B → Shape B → Shape B

def Values {B : Type} (v : B → Type) : Shape B → Type
  | .leaf b => v b
  | .pair a b => Values v a × Values v b

def pairChart {A A' B B' : Type} (u : A ≃ A') (v : B ≃ B') : (A × B) ≃ (A' × B') where
  toFun := fun x => ⟨u x.1,v x.2⟩
  invFun := fun x => ⟨u.symm x.1,v.symm x.2⟩
  left_inv := by rintro ⟨a,b⟩; simp only [Equiv.symm_apply_apply]
  right_inv := by rintro ⟨a,b⟩; simp only [Equiv.apply_symm_apply]

def shapeChart {B : Type} {v v' : B → Type} (u : (b : B) → v b ≃ v' b) :
    (a : Shape B) → Values v a ≃ Values v' a
  | .leaf b => u b
  | .pair a b => pairChart (shapeChart u a) (shapeChart u b)

def identityMechanism (A : Type) : PartialMechanism A A where
  Domain := fun _ => Unit
  output := fun a _ => a

/-- Formation is indexed by the actual computed partial mechanism. Primitive and
joint names are members of fixed original inventories, not arbitrary maps. -/
inductive Formation {B : Type} (v : B → Type)
    (P : Shape B → Shape B → Type)
    (meaning : {a b : Shape B} → P a b → PartialMechanism (Values v a) (Values v b))
    (J : {a b c : Shape B} → PartialMechanism (Values v a) (Values v b) →
      PartialMechanism (Values v a) (Values v c) → Type)
    (jointMeaning : {a b c : Shape B} → {f : PartialMechanism (Values v a) (Values v b)} →
      {g : PartialMechanism (Values v a) (Values v c)} → J f g →
      (x : Values v a) → f.Domain x → g.Domain x → Type) :
    {a b : Shape B} → PartialMechanism (Values v a) (Values v b) → Type 1 where
  | atom {a b : Shape B} (i : P a b) : @Formation B v P (@meaning) (@J) (@jointMeaning) a b (meaning i)
  | identity (a : Shape B) : @Formation B v P (@meaning) (@J) (@jointMeaning) a a (identityMechanism (Values v a))
  | graft {a b c : Shape B} {f : PartialMechanism (Values v a) (Values v b)}
      {g : PartialMechanism (Values v b) (Values v c)} :
      @Formation B v P (@meaning) (@J) (@jointMeaning) a b f → @Formation B v P (@meaning) (@J) (@jointMeaning) b c g →
      @Formation B v P (@meaning) (@J) (@jointMeaning) a c (composeMechanisms f g)
  | shared {a b c : Shape B} {f : PartialMechanism (Values v a) (Values v b)}
      {g : PartialMechanism (Values v a) (Values v c)}
      (left : @Formation B v P (@meaning) (@J) (@jointMeaning) a b f)
      (right : @Formation B v P (@meaning) (@J) (@jointMeaning) a c g) (joint : J f g) :
      @Formation B v P (@meaning) (@J) (@jointMeaning) a (.pair b c)
        (sharedMechanism f g (jointMeaning joint))

section Networks
variable {B : Type} {v v' : B → Type}
  {P : Shape B → Shape B → Type}
  {meaning : {a b : Shape B} → P a b → PartialMechanism (Values v a) (Values v b)}
  {J : {a b c : Shape B} → PartialMechanism (Values v a) (Values v b) →
    PartialMechanism (Values v a) (Values v c) → Type}
  {jointMeaning : {a b c : Shape B} → {f : PartialMechanism (Values v a) (Values v b)} →
    {g : PartialMechanism (Values v a) (Values v c)} → J f g →
    (x : Values v a) → f.Domain x → g.Domain x → Type}
  (u : (b : B) → v b ≃ v' b)

/-- Recursive local evaluation with its DERIVED square. It never rechooses a
source operand or reconstructs a receipt from mere existence. -/
noncomputable def interpretFormation {a b : Shape B} {f : PartialMechanism (Values v a) (Values v b)}
    (n : @Formation B v P (@meaning) (@J) (@jointMeaning) a b f) :
    (input : Values v a) → (newInput : Values v' a) →
    (inputChart : shapeChart u a input = newInput) → (receipt : f.Domain input) →
    { result : Values v' b // result = shapeChart u b (f.output input receipt) } :=
  @Formation.rec B v P (@meaning) (@J) (@jointMeaning)
    (fun {ia ib} source _ =>
      (input : Values v ia) → (newInput : Values v' ia) →
      (inputChart : shapeChart u ia input = newInput) → (receipt : source.Domain input) →
      { result : Values v' ib // result = shapeChart u ib (source.output input receipt) })
    (fun {ia ib} i input newInput inputChart receipt =>
      ⟨(changeOutput (changeInput (meaning i) (shapeChart u ia)) (shapeChart u ib)).output
        newInput ⟨input,receipt,⟨inputChart⟩⟩,rfl⟩)
    (fun _ _ newInput inputChart _ => ⟨newInput,inputChart.symm⟩)
    (fun {_ia _ib _ic} {_first _second} _left _right ihLeft ihRight input newInput inputChart receipt =>
      let middle := ihLeft input newInput inputChart receipt.1
      let finish := ihRight _ middle.val middle.property.symm receipt.2
      ⟨finish.val,finish.property⟩)
    (fun {_ia _ib _ic} {_first _second} _left _right _joint ihLeft ihRight input newInput inputChart receipt =>
      let l := ihLeft input newInput inputChart receipt.1
      let r := ihRight input newInput inputChart receipt.2.1
      ⟨⟨l.val,r.val⟩,by apply Prod.ext; exact l.property; exact r.property⟩)
    a b f n

noncomputable def chartedMechanism {a b : Shape B} {f : PartialMechanism (Values v a) (Values v b)}
    (n : @Formation B v P (@meaning) (@J) (@jointMeaning) a b f) : PartialMechanism (Values v' a) (Values v' b) where
  Domain := coordinateDomain f.Domain (shapeChart u a)
  output := fun newInput d => (interpretFormation u n d.1 newInput d.2.2.down d.2.1).val

theorem charted_output_is_original {a b : Shape B} {f : PartialMechanism (Values v a) (Values v b)}
    (n : @Formation B v P (@meaning) (@J) (@jointMeaning) a b f) (newInput : Values v' a)
    (d : (chartedMechanism u n).Domain newInput) :
    (chartedMechanism u n).output newInput d = shapeChart u b (f.output d.1 d.2.1) :=
  (interpretFormation u n d.1 newInput d.2.2.down d.2.1).property

def networkUseEquiv {a b : Shape B} {f : PartialMechanism (Values v a) (Values v b)}
    (n : @Formation B v P (@meaning) (@J) (@jointMeaning) a b f) :
    MechanismUse f ≃ MechanismUse (chartedMechanism u n) :=
  coordinateUseEquiv f (shapeChart u a)

def networkDomainEquiv {a b : Shape B} {f : PartialMechanism (Values v a) (Values v b)}
    (n : @Formation B v P (@meaning) (@J) (@jointMeaning) a b f) (input : Values v a) :
    f.Domain input ≃ (chartedMechanism u n).Domain (shapeChart u a input) :=
  coordinateDomainEquivAtImage f.Domain (shapeChart u a) input

theorem network_domain_reflects_original {a b : Shape B}
    {f : PartialMechanism (Values v a) (Values v b)}
    (n : @Formation B v P (@meaning) (@J) (@jointMeaning) a b f) (newInput : Values v' a) :
    Nonempty ((chartedMechanism u n).Domain newInput) ↔
      Nonempty (f.Domain ((shapeChart u a).symm newInput)) :=
  coordinate_domain_reflects_original f.Domain (shapeChart u a) newInput

theorem original_probe_is_preserved {a b : Shape B}
    {f : PartialMechanism (Values v a) (Values v b)}
    (n : @Formation B v P (@meaning) (@J) (@jointMeaning) a b f) {Answer : Type}
    (probe : Values v b → Answer) (input : Values v a) (d : f.Domain input) :
    probe ((shapeChart u b).symm ((chartedMechanism u n).output (shapeChart u a input)
      ((networkDomainEquiv u n input) d))) = probe (f.output input d) := by
  change probe ((shapeChart u b).symm ((chartedMechanism u n).output
    (shapeChart u a input) ⟨input,d,⟨rfl⟩⟩)) = probe (f.output input d)
  rw [charted_output_is_original,Equiv.symm_apply_apply]

theorem all_original_probe_support_is_preserved {a b : Shape B}
    {f : PartialMechanism (Values v a) (Values v b)}
    (n : @Formation B v P (@meaning) (@J) (@jointMeaning) a b f) {Answer : Type}
    (probe : Values v b → Answer) (input : Values v a) (answer : Answer) :
    (∃ d : (chartedMechanism u n).Domain (shapeChart u a input),
      probe ((shapeChart u b).symm ((chartedMechanism u n).output (shapeChart u a input) d)) = answer) ↔
    (∃ d : f.Domain input, probe (f.output input d) = answer) := by
  let e := networkDomainEquiv u n input
  constructor
  · rintro ⟨d,h⟩
    refine ⟨e.symm d,?_⟩
    have square := original_probe_is_preserved u n probe input (e.symm d)
    have back : e (e.symm d) = d := e.apply_symm_apply d
    change probe ((shapeChart u b).symm ((chartedMechanism u n).output _ (e (e.symm d)))) = _ at square
    rw [back] at square
    exact square.symm.trans h
  · rintro ⟨d,h⟩
    exact ⟨e d,(original_probe_is_preserved u n probe input d).trans h⟩

/-- This is preservation of the whole actual graph, not an exchange of universal
probe quantification with an existential choice of an output. -/
theorem whole_network_receipt_roundtrip {a b : Shape B}
    {f : PartialMechanism (Values v a) (Values v b)}
    (n : @Formation B v P (@meaning) (@J) (@jointMeaning) a b f) (d : MechanismUse f) :
    (networkUseEquiv u n).symm ((networkUseEquiv u n) d) = d :=
  (networkUseEquiv u n).left_inv d
end Networks

/-- An original status graph is kept whole, independent of positive coupling use. -/
def statusMechanism {V : Type} (m : SourcePrimitive V) : PartialMechanism V m.Status where
  Domain := fun x => Σ status : m.Status, m.StatusGraph x status
  output := fun _ d => d.1

inductive NativeBase where
  | frame | operand | leftSpace | rightSpace | leftScalar | rightScalar | status

section Native
variable {I : Type} {D : I} {y : OriginalYD I D}
  {k : OriginalParticleInputs y} {R : ResponseGraphs k}
  (p : Protocol R) (G : NativeFamily (programme p)) (rep : NativeRep G)
  (m : SourcePrimitive (OutputCarrier p G rep))

def nativeCarrier : NativeBase → Type
  | .frame => SourceFrame R
  | .operand => OutputCarrier p G rep
  | .leftSpace => m.WLeft
  | .rightSpace => m.WRight
  | .leftScalar => m.SLeft
  | .rightScalar => m.SRight
  | .status => m.Status

inductive NativeAtom : Shape NativeBase → Shape NativeBase → Type where
  | leftAction : NativeAtom (.leaf .operand) (.leaf .leftSpace)
  | rightAction : NativeAtom (.leaf .operand) (.leaf .rightSpace)
  | leftDetector : NativeAtom (.leaf .leftSpace) (.leaf .leftScalar)
  | rightDetector : NativeAtom (.leaf .rightSpace) (.leaf .rightScalar)
  | diagnostic : NativeAtom (.leaf .operand) (.leaf .status)
  | application (q : Request p) : NativeAtom (.leaf .frame) (.leaf .frame)

def nativeMeaning {a b : Shape NativeBase} (i : NativeAtom p a b) :
    PartialMechanism (Values (nativeCarrier p G rep m) a) (Values (nativeCarrier p G rep m) b) :=
  match i with
  | .leftAction => m.leftAction
  | .rightAction => m.rightAction
  | .leftDetector => m.leftDetector
  | .rightDetector => m.rightDetector
  | .diagnostic => statusMechanism m
  | .application q => nativeMechanism p q

/-- The original coupling Joint is the sole shared-node annotation in this actual
inventory. No arbitrary marginal pair is promoted to source joint admission. -/
inductive NativeJoint : {a b c : Shape NativeBase} →
    PartialMechanism (Values (nativeCarrier p G rep m) a) (Values (nativeCarrier p G rep m) b) →
    PartialMechanism (Values (nativeCarrier p G rep m) a) (Values (nativeCarrier p G rep m) c) → Type where
  | coupling : NativeJoint (a := .leaf .operand) (b := .leaf .leftScalar) (c := .leaf .rightScalar)
      (composeMechanisms m.leftAction m.leftDetector)
      (composeMechanisms m.rightAction m.rightDetector)

def nativeJointMeaning {a b c : Shape NativeBase}
    {f : PartialMechanism (Values (nativeCarrier p G rep m) a) (Values (nativeCarrier p G rep m) b)}
    {g : PartialMechanism (Values (nativeCarrier p G rep m) a) (Values (nativeCarrier p G rep m) c)}
    (j : NativeJoint p G rep m f g) : (x : Values (nativeCarrier p G rep m) a) →
      f.Domain x → g.Domain x → Type :=
  match j with
  | .coupling => m.Joint

abbrev NativeFormation {a b : Shape NativeBase}
    (f : PartialMechanism (Values (nativeCarrier p G rep m) a) (Values (nativeCarrier p G rep m) b)) :=
  @Formation NativeBase (nativeCarrier p G rep m) (NativeAtom p)
    (@nativeMeaning I D y k R p G rep m) (@NativeJoint I D y k R p G rep m)
    (@nativeJointMeaning I D y k R p G rep m) a b f

def nativeCouplingNetwork : NativeFormation p G rep m (a := .leaf .operand)
    (b := .pair (.leaf .leftScalar) (.leaf .rightScalar)) (coupling m) :=
  let leftAction : NativeFormation p G rep m (a := .leaf .operand)
      (b := .leaf .leftSpace) m.leftAction := Formation.atom (NativeAtom.leftAction (p := p))
  let leftDetector : NativeFormation p G rep m (a := .leaf .leftSpace)
      (b := .leaf .leftScalar) m.leftDetector := Formation.atom (NativeAtom.leftDetector (p := p))
  let rightAction : NativeFormation p G rep m (a := .leaf .operand)
      (b := .leaf .rightSpace) m.rightAction := Formation.atom (NativeAtom.rightAction (p := p))
  let rightDetector : NativeFormation p G rep m (a := .leaf .rightSpace)
      (b := .leaf .rightScalar) m.rightDetector := Formation.atom (NativeAtom.rightDetector (p := p))
  Formation.shared (Formation.graft leftAction leftDetector)
    (Formation.graft rightAction rightDetector) (NativeJoint.coupling (p := p) (G := G) (rep := rep) (m := m))

def nativeStatusNetwork : NativeFormation p G rep m (a := .leaf .operand)
    (b := .leaf .status) (statusMechanism m) := Formation.atom (NativeAtom.diagnostic (p := p))

def nativeApplicationNetwork (q : Request p) : NativeFormation p G rep m
    (a := .leaf .frame) (b := .leaf .frame) (nativeMechanism p q) :=
  Formation.atom (NativeAtom.application (p := p) q)

def nativeCarrierPrime (V' : Type) : NativeBase → Type
  | .frame => SourceFrame R
  | .operand => V'
  | .leftSpace => m.WLeft
  | .rightSpace => m.WRight
  | .leftScalar => m.SLeft
  | .rightScalar => m.SRight
  | .status => m.Status

def nativeBaseChart {V' : Type} (u : OutputCarrier p G rep ≃ V') :
    (b : NativeBase) → nativeCarrier p G rep m b ≃ nativeCarrierPrime p G rep m V' b
  | .frame => Equiv.refl _
  | .operand => u
  | .leftSpace => Equiv.refl _
  | .rightSpace => Equiv.refl _
  | .leftScalar => Equiv.refl _
  | .rightScalar => Equiv.refl _
  | .status => Equiv.refl _

noncomputable def nativeCouplingRecipe {V' : Type} (u : OutputCarrier p G rep ≃ V') :
    PartialMechanism V' (m.SLeft × m.SRight) :=
  chartedMechanism (P := NativeAtom p) (meaning := @nativeMeaning I D y k R p G rep m)
    (J := @NativeJoint I D y k R p G rep m) (jointMeaning := @nativeJointMeaning I D y k R p G rep m) (nativeBaseChart p G rep m u)
    (a := .leaf .operand) (b := .pair (.leaf .leftScalar) (.leaf .rightScalar))
    (f := coupling m) (nativeCouplingNetwork p G rep m)

theorem native_network_keeps_original_joint_domain {V' : Type}
    (u : OutputCarrier p G rep ≃ V') (newInput : V') :
    (nativeCouplingRecipe p G rep m u).Domain newInput =
      coordinateDomain (coupling m).Domain u newInput := rfl

theorem native_coupling_network_matches_pointed_primitive {V' : Type}
    (u : OutputCarrier p G rep ≃ V')
    (admission : SourcePrimitive (OutputCarrier p G rep) → (OutputCarrier p G rep ≃ V') → Type)
    (ctxUse : AdmittedPointedUse p G rep m u admission) :
    (nativeCouplingRecipe p G rep m u).output ctxUse.chart.coordinate
      ⟨rep.outputRealized,ctxUse.originalDomain,⟨ctxUse.chart.realizes⟩⟩ =
      chartPair p G rep m u admission ctxUse := by
  unfold nativeCouplingRecipe
  rw [charted_output_is_original]
  rfl

theorem native_status_network_keeps_actual_diagnostic {V' : Type}
    (u : OutputCarrier p G rep ≃ V')
    (d : (statusMechanism m).Domain rep.outputRealized) :
    (chartedMechanism (P := NativeAtom p) (meaning := @nativeMeaning I D y k R p G rep m)
    (J := @NativeJoint I D y k R p G rep m) (jointMeaning := @nativeJointMeaning I D y k R p G rep m) (nativeBaseChart p G rep m u) (nativeStatusNetwork p G rep m)).output
      (u rep.outputRealized) ⟨rep.outputRealized,d,⟨rfl⟩⟩ = d.1 := by
  rw [charted_output_is_original]
  rfl

theorem actual_native_context_probe_is_preserved {V' : Type}
    (u : OutputCarrier p G rep ≃ V') {b : Shape NativeBase}
    {f : PartialMechanism (OutputCarrier p G rep) (Values (nativeCarrier p G rep m) b)}
    (n : NativeFormation p G rep m (a := .leaf .operand) f)
    {Answer : Type} (probe : Values (nativeCarrier p G rep m) b → Answer)
    (d : f.Domain rep.outputRealized) :
    probe ((shapeChart (nativeBaseChart p G rep m u) b).symm
      ((chartedMechanism (P := NativeAtom p) (meaning := @nativeMeaning I D y k R p G rep m)
    (J := @NativeJoint I D y k R p G rep m) (jointMeaning := @nativeJointMeaning I D y k R p G rep m) (nativeBaseChart p G rep m u) n).output (u rep.outputRealized)
        ((networkDomainEquiv (P := NativeAtom p) (meaning := @nativeMeaning I D y k R p G rep m)
    (J := @NativeJoint I D y k R p G rep m) (jointMeaning := @nativeJointMeaning I D y k R p G rep m) (nativeBaseChart p G rep m u) n rep.outputRealized) d))) =
      probe (f.output rep.outputRealized d) :=
  original_probe_is_preserved (P := NativeAtom p) (meaning := @nativeMeaning I D y k R p G rep m)
    (J := @NativeJoint I D y k R p G rep m) (jointMeaning := @nativeJointMeaning I D y k R p G rep m) (nativeBaseChart p G rep m u) n probe rep.outputRealized d
end Native
end AASC.SMOriginalContextNetwork
