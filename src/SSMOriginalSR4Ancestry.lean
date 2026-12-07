import SSMOriginalAuthoritativeNormalization

/-! Original SR4 Def8.1 Krep/Kprod at the SAME generated source presentation.
Krep receives actual SSR3 ancestor membership, including its original product
coverage; Kprod receives actual SSR2 membership of that ancestor's product.
The predicates inspect the corresponding parent projections, not whole-C
literal identity and not arbitrary representation/product labels. Their point
membership is constructed from original upstream qualified objects. This is
not full SR4 survival, arbitrary raw-candidate classification, or descent of
all predicates to the still-open original shared realization quotient. -/
namespace AASC.SR4Ancestry
open AASC.SMA5 AASC.SMChargeAttachment AASC.SMAbelianAction
  AASC.SMAuthoritativeRatio AASC.SMAuthoritativeNormalization
  AASC.SMSourceChargeInput
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {I : Type} {D : I} {y : OriginalYD I D} {m : SourceModules y}

/-- Original SR4 Krep: the representation parent is an actual qualified SSR3
source object, not a freely supplied representation label. No charge-coordinate,
anomaly or residual equality is added to this ancestry predicate. -/
def Krep (g : OriginalQualifications m) (C : ChargeData m) : Prop :=
  ∃ p : RepresentationPoint m g, representationData p = C.parentRepresentation

/-- Original SR4 Kprod: the SAME representation parent's product is in the
original SSR2 survivor arena; an unrelated product factorization cannot witness it. -/
def Kprod (g : OriginalQualifications m) (C : ChargeData m) : Prop :=
  ∃ p : ProductPoint m g, p.val = C.parentRepresentation.parentProduct

theorem original_source_projection_satisfies_Krep
    {g : OriginalQualifications m} (p : RepresentationPoint m g) :
    Krep g (projectCharge p) :=
  ⟨p,(projected_charge_has_original_SR3_parent p).symm⟩

/-- Dependency direction is inherited: the original SSR3 point already carries
its SSR2 ancestor and original product-incidence qualification. No new product
survival certificate or selector is introduced. -/
theorem original_Krep_carries_its_product_ancestor
    {g : OriginalQualifications m} (C : ChargeData m) (h : Krep g C) : Kprod g C := by
  cases h with
  | intro p hp =>
      exact ⟨p.parent,congrArg (fun r : RepresentationData m => r.parentProduct) hp⟩

theorem original_source_projection_satisfies_Kprod
    {g : OriginalQualifications m} (p : RepresentationPoint m g) :
    Kprod g (projectCharge p) :=
  original_Krep_carries_its_product_ancestor (projectCharge p)
    (original_source_projection_satisfies_Krep p)

variable {c : ResponseCore m} {g : OriginalQualifications m}
  (rest : OriginalChargeRest m.chargeSite) [Monoid rest.Q.Carrier]
  (baseCoupling : rest.Q.Carrier) (s : SourceRatioProgramme c)

/-- The actual accepted573 receiver, with its source-defined normalization and
ratio fields, is retained. Its original PSM4/SR2/SR3 premises remain explicit. -/
abbrev sourcePoint (q : QualifiedSource (g := g) rest baseCoupling s) : RepresentationPoint m g :=
  receivePoint q

def candidate (q : QualifiedSource (g := g) rest baseCoupling s) : ChargeData m :=
  projectCharge (sourcePoint rest baseCoupling s q)

/-- Construct the actual attachment for EVERY existing source feature operand.
The four-family inventory is the accepted original558 inventory; no nonempty
optional feature, inverse parent selector, or new load-bearing query is assumed. -/
def attachedOperand (q : QualifiedSource (g := g) rest baseCoupling s)
    (f : SourceFeature (sourcePoint rest baseCoupling s q)) (a : SourceOperand f) :
    ChargeAttachment (sourcePoint rest baseCoupling s q)
      (responseChargeClass (sourcePoint rest baseCoupling s q) (operandUse f a).response) :=
  coordinateAttachment (operandUse f a)

theorem assembled_operand_retains_entire_original_use
    (q : QualifiedSource (g := g) rest baseCoupling s)
    (f : SourceFeature (sourcePoint rest baseCoupling s q)) (a : SourceOperand f) :
    (attachedOperand rest baseCoupling s q f a).use = operandUse f a := rfl

/-- Same-source E/V/alpha, retained-response authority, product role and product
incidence receipt are retained as the WHOLE original use. No weaker charge-class
or label equality replaces them in the assembly. -/
theorem assembled_operand_has_actual_original_product_incidence
    (q : QualifiedSource (g := g) rest baseCoupling s)
    (f : SourceFeature (sourcePoint rest baseCoupling s q)) (a : SourceOperand f) :
    (attachedOperand rest baseCoupling s q f a).use.productRole = (operandUse f a).productRole ∧
    (attachedOperand rest baseCoupling s q f a).use.productWitness = (operandUse f a).productWitness :=
  ⟨rfl,rfl⟩

/-- Actual original producer qualifications, exposed at this SAME C parent.
These are explicitly received upstream laws, not newly derived SR2/SR3 producers. -/
theorem original_ancestor_qualifications_are_retained
    (q : QualifiedSource (g := g) rest baseCoupling s) :
    (∀ k, g.SR3 k (candidate rest baseCoupling s q).parentRepresentation) ∧
    (∀ k, g.SR2 k (candidate rest baseCoupling s q).parentRepresentation.parentProduct) :=
  ⟨q.sr3,q.sr2⟩

/-- The actual representation-response readback is reused on every original
feature operand/role/query; no supplied desired reply or partial new domain is used. -/
theorem assembled_operand_keeps_original_representation_readback
    (q : QualifiedSource (g := g) rest baseCoupling s)
    (f : SourceFeature (sourcePoint rest baseCoupling s q)) (a : SourceOperand f)
    (r : LedgerRole) (t : m.chargeSite.Query r) :
    (candidate rest baseCoupling s q).C.Q.read
      ((candidate rest baseCoupling s q).C.Q.Q
        (responseChargeClass (sourcePoint rest baseCoupling s q) (operandUse f a).response)) r t =
      Quotient.mk (m.chargeSite.answerEq r t)
        (m.responseChargeRead (sourcePoint rest baseCoupling s q).parent.val.A.val
          (operandUse f a).response r t) :=
  projected_coordinate_preserves_original_response_witness (operandUse f a) r t

/-- Close the TWO original ancestry predicates for the actual generated C,
with both parents and every source feature operand fixed to that SAME qualified
source. Other twelve original predicates, fullWit, original quotient descent and
connected-root acceptance are neither assumed nor concluded. -/
theorem actual_source_closes_original_Krep_Kprod
    (q : QualifiedSource (g := g) rest baseCoupling s) :
    Krep g (candidate rest baseCoupling s q) ∧
    Kprod g (candidate rest baseCoupling s q) ∧
    (candidate rest baseCoupling s q).parentRepresentation =
      representationData (sourcePoint rest baseCoupling s q) ∧
    (candidate rest baseCoupling s q).parentRepresentation.parentProduct =
      (sourcePoint rest baseCoupling s q).parent.val ∧
    (∀ (f : SourceFeature (sourcePoint rest baseCoupling s q)) (a : SourceOperand f),
      (attachedOperand rest baseCoupling s q f a).use = operandUse f a) :=
  ⟨original_source_projection_satisfies_Krep (sourcePoint rest baseCoupling s q),
    original_source_projection_satisfies_Kprod (sourcePoint rest baseCoupling s q),
    projected_charge_has_original_SR3_parent (sourcePoint rest baseCoupling s q),
    projected_charge_has_original_SR2_ancestor (sourcePoint rest baseCoupling s q),
    fun f a => assembled_operand_retains_entire_original_use rest baseCoupling s q f a⟩

end AASC.SR4Ancestry
