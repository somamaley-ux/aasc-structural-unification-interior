import SSMOriginalUnbrProfile

/-! Original PSM3 local carrier/alpha source-result join (Defs4.1–4.3).
Actual source and result sites are formed from575 partial native operations.
V and relational alpha are ORIGINAL conditional AlgRef data only on this image;
no global all-domain extension, result selector or total realization is assumed.
The independent formation reader and its primitive witness law remain explicit.
Application/status images below are COMPUTED from actual original graph entries.
The restricted fields feed existing567 OriginalModuleInputs before fresh q.
This fixes result-side typing; it does NOT establish independent rho/action laws,
A6 RepRaw incidence, whole RedRep/other-port authority, original ~ch/Mraw or5A.
-/
namespace AASC.SMOriginalAlgebraImage
open AASC.SMA5 AASC.SMA6 AASC.SMPreparedSource AASC.SMChargeAttachment
  AASC.SMA4Origin
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {I : Type} {D : I} {y : OriginalYD I D}
  {k : OriginalParticleInputs y} {f : Formation y} {R : ResponseGraphs k}

abbrev LocalSite (k : OriginalParticleInputs y) := Σ U : y.roles.Domain, k.ParticleClass U

/-- Inputs are retained even when their E carrier is empty. Results are the
ACTUAL classified targets, not a presumed second formation index. -/
inductive UsedSite (p : Programme R f) : LocalSite k → Prop where
  | input (i : ParticleIndex k f) : UsedSite p ⟨localDomain i,localParticle i⟩
  | result {i : ParticleIndex k f} {e : NativeE R i} {r : LedgerRole} {q : p.AD r}
      (entry : ApplicationEntry p i e r q) :
      UsedSite p ⟨p.target i e r q entry.domain,p.targetParticle i e r q entry.domain⟩

abbrev Site (p : Programme R f) := {s : LocalSite k // UsedSite p s}

def inputSite (p : Programme R f) (i : ParticleIndex k f) : Site p :=
  ⟨⟨localDomain i,localParticle i⟩,.input i⟩

def resultSite {p : Programme R f} {i : ParticleIndex k f} {e : NativeE R i}
    {r : LedgerRole} {q : p.AD r} (entry : ApplicationEntry p i e r q) : Site p :=
  ⟨⟨p.target i e r q entry.domain,p.targetParticle i e r q entry.domain⟩,.result entry⟩

/-- Original PSM3 conditional carrier/alpha data at ACTUAL (U,pi) sites.
No field mentions source-image equality, RedRep, standing, survival or Mraw.
The independent input reader/law is the original Th5.2 primitive interface.
No independent algebraic action is declared to have been constructed. -/
structure LocalAlgRef (p : Programme R f) (out : OriginalOutput p) where
  Algebra : Type
  V : Algebra → Site p → Type
  alpha : (a : Algebra) → (s : Site p) → R.E s.val.1 s.val.2 → V a s → Type
  inputRead : (a : Algebra) → (i : ParticleIndex k f) → V a (inputSite p i) →
    (r : LedgerRole) → (q : p.AD r) → p.RawAnswer r q
  inputPreserves : ∀ a i e v, alpha a (inputSite p i) e v → ∀ r q,
    (p.answerEq r q).r (originalRead p out i e r q) (inputRead a i v r q)

variable {p : Programme R f} {out : OriginalOutput p} (A : LocalAlgRef p out)

/-- Relational image of the WHOLE original application graph. Both native
endpoints, classified result, source action and SAME-result extraction survive.
An unrepresented target is not assigned a selected or fabricated result. -/
def ApplicationImage (a : A.Algebra) (i : ParticleIndex k f) (e : NativeE R i)
    (r : LedgerRole) (q : p.AD r) (v : A.V a (inputSite p i)) :=
  Σ entry : ApplicationEntry p i e r q,
    Σ w : A.V a (resultSite entry),
      A.alpha a (inputSite p i) e v ×
        A.alpha a (resultSite entry) entry.result.response w

/-- Original failed/status graph needs ONLY the input realization; an active
application or a realized target is not imposed on this branch. -/
def StatusImage (a : A.Algebra) (i : ParticleIndex k f) (e : NativeE R i)
    (r : LedgerRole) (q : p.AD r) (v : A.V a (inputSite p i)) :=
  Σ _entry : StatusEntry p i e r q, A.alpha a (inputSite p i) e v

def realizeApplication {a : A.Algebra} {i : ParticleIndex k f} {e : NativeE R i}
    {r : LedgerRole} {q : p.AD r} {v : A.V a (inputSite p i)}
    (entry : ApplicationEntry p i e r q) (w : A.V a (resultSite entry))
    (input : A.alpha a (inputSite p i) e v)
    (output : A.alpha a (resultSite entry) entry.result.response w) :
    ApplicationImage A a i e r q v := ⟨entry,w,input,output⟩

def realizeStatus {a : A.Algebra} {i : ParticleIndex k f} {e : NativeE R i}
    {r : LedgerRole} {q : p.AD r} {v : A.V a (inputSite p i)}
    (entry : StatusEntry p i e r q) (input : A.alpha a (inputSite p i) e v) :
    StatusImage A a i e r q v := ⟨entry,input⟩

theorem application_image_available_iff_actual_target_receipt
    {a : A.Algebra} {i : ParticleIndex k f} {e : NativeE R i}
    {r : LedgerRole} {q : p.AD r} {v : A.V a (inputSite p i)}
    (input : A.alpha a (inputSite p i) e v) :
    Nonempty (ApplicationImage A a i e r q v) ↔
      ∃ entry : ApplicationEntry p i e r q,
        Nonempty (Σ w : A.V a (resultSite entry),
          A.alpha a (resultSite entry) entry.result.response w) := by
  constructor
  · rintro ⟨⟨entry,w,_,output⟩⟩
    exact ⟨entry,⟨⟨w,output⟩⟩⟩
  · rintro ⟨entry,⟨⟨w,output⟩⟩⟩
    exact ⟨realizeApplication A entry w input output⟩

theorem status_image_does_not_require_an_active_application
    {a : A.Algebra} {i : ParticleIndex k f} {e : NativeE R i}
    {r : LedgerRole} {q : p.AD r} {v : A.V a (inputSite p i)}
    (input : A.alpha a (inputSite p i) e v) :
    Nonempty (StatusImage A a i e r q v) ↔ Nonempty (StatusEntry p i e r q) := by
  constructor
  · rintro ⟨⟨entry,_⟩⟩; exact ⟨entry⟩
  · rintro ⟨entry⟩; exact ⟨realizeStatus A entry input⟩

def realized_entry_keeps_original_domain_call_action_and_extraction
    {a : A.Algebra} {i : ParticleIndex k f} {e : NativeE R i}
    {r : LedgerRole} {q : p.AD r} {v : A.V a (inputSite p i)}
    (x : ApplicationImage A a i e r q v) :
    actionGraph R (p.call i e r q x.1.domain) e x.1.result.response ×
      p.boundaryExtraction i e r q x.1.domain x.1.result x.1.boundary :=
  ⟨x.1.action,x.1.extraction⟩

theorem realized_result_keeps_its_actual_target_site
    {a : A.Algebra} {i : ParticleIndex k f} {e : NativeE R i}
    {r : LedgerRole} {q : p.AD r} {v : A.V a (inputSite p i)}
    (x : ApplicationImage A a i e r q v) :
    (resultSite x.1).val =
      ⟨p.target i e r q x.1.domain,p.targetParticle i e r q x.1.domain⟩ := rfl

theorem source_image_reports_same_classified_result
    {a : A.Algebra} {i : ParticleIndex k f} {e : NativeE R i}
    {r : LedgerRole} {q : p.AD r} {v : A.V a (inputSite p i)}
    (x : ApplicationImage A a i e r q v) :
    p.supportsBoundary r q (originalRead p out i e r q) x.1.boundary :=
  actual_application_result_is_reported p out x.1

theorem source_image_preserves_actual_status
    {a : A.Algebra} {i : ParticleIndex k f} {e : NativeE R i}
    {r : LedgerRole} {q : p.AD r} {v : A.V a (inputSite p i)}
    (x : StatusImage A a i e r q v) :
    p.supportsStatus r q (originalRead p out i e r q) x.1.status :=
  actual_status_is_preserved p out x.1

/-- Genuine independent reader consequence of the ORIGINAL primitive witness
law; not a reader defined by choosing a source representative. -/
theorem independent_algebraic_reader_reports_same_classified_result
    {a : A.Algebra} {i : ParticleIndex k f} {e : NativeE R i}
    {r : LedgerRole} {q : p.AD r} {v : A.V a (inputSite p i)}
    (x : ApplicationImage A a i e r q v) :
    p.supportsBoundary r q (A.inputRead a i v r q) x.1.boundary :=
  ((p.boundarySupportStable r q _ _ (A.inputPreserves a i e v x.2.2.1 r q))
    x.1.boundary).mp (source_image_reports_same_classified_result A x)

theorem independent_algebraic_reader_preserves_actual_status
    {a : A.Algebra} {i : ParticleIndex k f} {e : NativeE R i}
    {r : LedgerRole} {q : p.AD r} {v : A.V a (inputSite p i)}
    (x : StatusImage A a i e r q v) :
    p.supportsStatus r q (A.inputRead a i v r q) x.1.status :=
  ((p.statusSupportStable r q _ _ (A.inputPreserves a i e v x.2 r q))
    x.1.status).mp (source_image_preserves_actual_status A x)

/-- Only the OTHER original module data. V/alpha/read/readback are installed
from the same actual source/result family and cannot be supplied in parallel.
All qualifications here remain original conditional primitives, before q. -/
structure OtherInputs (A : LocalAlgRef p out) where
  SectorLedger : Type
  ProductStatus : SectorLedger → Type
  CoupledLedger : SectorLedger → Type
  ProductRole : (s : SectorLedger) → ProductStatus s → CoupledLedger s → Type
  algebraQualified : A.Algebra → Prop
  retainedResponse : (a : A.Algebra) →
    NativeResponse (responseSource p out) (fun i => A.V a (inputSite p i))
      (fun i e v => A.alpha a (inputSite p i) e v) → Prop
  repLedger : A.Algebra → y.roles.representation y.target
  repLedgerSource : ∀ a, repLedger a = y.anchors.representation
  chLedger : A.Algebra → y.roles.charge y.target
  chLedgerSource : ∀ a, chLedger a = p.sourceLedger
  productIncidence : (s : SectorLedger) → (prod : ProductStatus s) → (c : CoupledLedger s) →
    (a : A.Algebra) →
    NativeResponse (responseSource p out) (fun i => A.V a (inputSite p i))
      (fun i e v => A.alpha a (inputSite p i) e v) → ProductRole s prod c → Type
  chargeQualified : AbelianRefinement (responseSource p out).chargeSite → Prop
  DefBase : Type

def moduleInputs (m : OtherInputs A) : OriginalModuleInputs (responseSource p out) where
  SectorLedger := m.SectorLedger
  ProductStatus := m.ProductStatus
  CoupledLedger := m.CoupledLedger
  ProductRole := m.ProductRole
  Algebra := A.Algebra
  algebraQualified := m.algebraQualified
  V := fun a i => A.V a (inputSite p i)
  alpha := fun a i e v => A.alpha a (inputSite p i) e v
  algebraRead := A.inputRead
  alphaPreserves := A.inputPreserves
  retainedResponse := m.retainedResponse
  repLedger := m.repLedger
  repLedgerSource := m.repLedgerSource
  chLedger := m.chLedger
  chLedgerSource := m.chLedgerSource
  productIncidence := m.productIncidence
  chargeQualified := m.chargeQualified
  DefBase := m.DefBase

section ActualPreparedSource
variable {d : OriginalPreparation y} {R0 : ResponseGraphs d.particles}
  (p0 : Programme R0 d.formation) (out0 : OriginalOutput p0)
  (A0 : LocalAlgRef p0 out0) (m : OtherInputs A0)
  {Z : Type} {F : OriginalResidualCarriers (sourcePreparation d p0 out0) Z}
  (V0 : OriginalFullV (sourcePreparation d p0 out0) Z F)

theorem actual_modules_receive_same_original_source_result_carrier
    (a : A0.Algebra) (i : ParticleIndex d.particles d.formation) :
    (modules V0 (moduleInputs A0 m)).V a i = A0.V a (inputSite p0 i) := rfl

theorem actual_modules_receive_original_relational_alpha
    (a : A0.Algebra) (i : ParticleIndex d.particles d.formation)
    (e : NativeE R0 i) (v : A0.V a (inputSite p0 i)) :
    (modules V0 (moduleInputs A0 m)).alpha a i e v =
      A0.alpha a (inputSite p0 i) e v := rfl

end ActualPreparedSource
end AASC.SMOriginalAlgebraImage
