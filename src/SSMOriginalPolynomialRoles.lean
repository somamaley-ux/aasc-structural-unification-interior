import SSMOriginalNeutralSourceInputs
import SSMOriginalInternalCharts

/-! Frozen N2/S1.4: literal restrictions of the already constructed056/669
polynomial field action, received through693 at its original source hypotheses.
No five independently labelled native ports are inputs. The four composites
are COMPUTED from the whole Quark tensor and lepton doublet. The charged
singlet slots keep the actual ColorDual/all-left convention of056; this is
not an unproved conversion to physical right-handed fields. A weak component
is not asserted invariant under SU(2): the FULL field is acted on first.
Original source-role licensing is retained, not manufactured by these maps.
Full MGN4 OY/joint678 bridge incidence, physical component-probe admission,
ancestral Eq6, full N2 and ROOT are not inferred from this polynomial branch.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace AASC.SMOriginalPolynomialRoles
open AASCKleinGordon.StructuralSM
  AASCKleinGordon.StructuralSM.ActualGauge
  AASCKleinGordon.StructuralSM.InvariantTrilinears
  AASCKleinGordon.StructuralSM.GradedGauge
  AASCKleinGordon.StructuralSM.GenerationPacket
  AASC.SMOriginalNeutralCanonicalCore AASC.SMOriginalNeutralInventory
  AASC.SMOriginalNeutralSourceInputs AASC.SMA5

/-- All original tensor/color/weak components at one source family and spin. -/
abbrev CellFields := Quark × Doublet × ColorDual × ColorDual × ℂ

/-- N; (charged LL,charged dual); (up QL,up dual); (down QL,down dual).
These are source-role operands, not selected coupling values or particles. -/
abbrev CellPorts := ℂ × (ℂ × ℂ) × (Color × ColorDual) × (Color × ColorDual)

def splitCell (x : CellFields) : CellPorts :=
  (x.2.1 0, (x.2.1 1,x.2.2.2.2),
    ((fun c => quarkCoordinates x.1 (c,0)),x.2.2.1),
    ((fun c => quarkCoordinates x.1 (c,1)),x.2.2.2.1))

def mergeCell (x : CellPorts) : CellFields :=
  (quarkCoordinates.symm (fun (c,w) => if w = 0 then x.2.2.1.1 c else x.2.2.2.1 c),
    (fun w => if w = 0 then x.1 else x.2.1.1),
    x.2.2.1.2,x.2.2.2.2,x.2.1.2)

theorem merge_split_cell (x : CellFields) : mergeCell (splitCell x) = x := by
  rcases x with ⟨q,l,u,d,e⟩
  have hq : quarkCoordinates.symm
      (fun (c,w) => if w = 0 then quarkCoordinates q (c,0)
        else quarkCoordinates q (c,1)) = q := by
    apply quarkCoordinates.injective
    rw [quarkCoordinates.apply_symm_apply]
    funext cw
    rcases cw with ⟨c,w⟩
    fin_cases w <;> simp
  have hl : (fun w : Fin 2 => if w = 0 then l 0 else l 1) = l := by
    funext w
    fin_cases w <;> simp
  exact congrArg₂ (fun a b => (a,b,u,d,e)) hq hl

theorem split_merge_cell (x : CellPorts) : splitCell (mergeCell x) = x := by
  rcases x with ⟨n,⟨l,e⟩,⟨u,uc⟩,⟨d,dc⟩⟩
  simp [splitCell,mergeCell]

def cellEquiv : CellFields ≃ CellPorts where
  toFun := splitCell
  invFun := mergeCell
  left_inv := merge_split_cell
  right_inv := split_merge_cell

variable {I : Type}

def fieldAt (x : ActualFieldTuple I) (i : I) (spin : Fin 2) : CellFields :=
  (x.1 (i,spin),x.2.1 (i,spin),x.2.2.1 (i,spin),
    x.2.2.2.1 (i,spin),x.2.2.2.2 (i,spin))

def ports (x : ActualFieldTuple I) : I × Fin 2 → CellPorts :=
  fun (i,spin) => splitCell (fieldAt x i spin)

def assemble (x : I × Fin 2 → CellPorts) : ActualFieldTuple I :=
  (fun is => (mergeCell (x is)).1,
   fun is => (mergeCell (x is)).2.1,
   fun is => (mergeCell (x is)).2.2.1,
   fun is => (mergeCell (x is)).2.2.2.1,
   fun is => (mergeCell (x is)).2.2.2.2)

theorem assemble_ports (x : ActualFieldTuple I) : assemble (ports x) = x := by
  apply Prod.ext
  · funext is
    exact congrArg (fun t : CellFields => t.1) (merge_split_cell (fieldAt x is.1 is.2))
  · apply Prod.ext
    · funext is
      exact congrArg (fun t : CellFields => t.2.1) (merge_split_cell (fieldAt x is.1 is.2))
    · apply Prod.ext
      · funext is
        exact congrArg (fun t : CellFields => t.2.2.1) (merge_split_cell (fieldAt x is.1 is.2))
      · apply Prod.ext
        · funext is
          exact congrArg (fun t : CellFields => t.2.2.2.1) (merge_split_cell (fieldAt x is.1 is.2))
        · funext is
          exact congrArg (fun t : CellFields => t.2.2.2.2) (merge_split_cell (fieldAt x is.1 is.2))

theorem ports_assemble (x : I × Fin 2 → CellPorts) : ports (assemble x) = x := by
  funext is
  exact split_merge_cell (x is)

def fieldPortsEquiv : ActualFieldTuple I ≃ (I × Fin 2 → CellPorts) where
  toFun := ports
  invFun := assemble
  left_inv := assemble_ports
  right_inv := ports_assemble

/-- Transport the existing WHOLE action. No marginal weak invariance is used. -/
def portAction (g : SMGroup) (x : I × Fin 2 → CellPorts) : I × Fin 2 → CellPorts :=
  ports (actualFieldRepresentation I g (assemble x))

theorem whole_field_port_action (g : SMGroup) (x : ActualFieldTuple I) :
    portAction g (ports x) = ports (actualFieldRepresentation I g x) := by
  unfold portAction
  rw [assemble_ports]

theorem complete_port_observation_reflects_field (x y : ActualFieldTuple I) :
    ports x = ports y ↔ x = y := (fieldPortsEquiv (I := I)).injective.eq_iff

variable [Fintype I] [DecidableEq I]

/-- The actual669 root projection, not a new source identification by count. -/
def canonicalRootPorts (z : EdgePhases I) (p : OriginalFamilyParameters)
    (x : RootedFields z p) : I × Fin 2 → CellPorts := ports (fieldCoordinates z p x)

theorem canonical_root_port_readback (z : EdgePhases I) (p : OriginalFamilyParameters)
    (x : RootedFields z p) (i : I) (spin : Fin 2) :
    canonicalRootPorts z p x (i,spin) =
      splitCell (fieldAt x (canonicalCandidateEquiv z p i) spin) := rfl

theorem canonical_root_whole_action (z : EdgePhases I) (p : OriginalFamilyParameters)
    (g : SMGroup) (x : RootedFields z p) :
    canonicalRootPorts z p (rootedRepresentation z p g x) =
      portAction g (canonicalRootPorts z p x) := by
  unfold canonicalRootPorts
  rw [field_coordinate_gauge_square,whole_field_port_action]

variable {U : Type} {D : U} {y : OriginalYD U D}
  {owner : y.a1.Presentation y.target}

/-- Retain the original licence for THIS literal field action. This is not
admission of a new native probe, a new696 occurrence or a physical adjoint. -/
def originalRepresentationLicence (s : SourceEntry y owner)
    (z : EdgePhases I) (p : OriginalFamilyParameters) (formed : s.CopyDomain I z p) :
    s.inherited.Qualified .representation (s.inherited.carrier .representation) ×
      s.inherited.roleLic I z p .representation (s.inherited.carrier .representation)
        (.representation (fun g x => actualFieldRepresentation I g x)) :=
  ⟨s.inherited.qualification .representation,s.roleFormation I z p formed .representation⟩

/-- The complete693 occupied source, including its original joint receipts,
indexes the four COMPUTED operands without selecting new representatives. -/
def occupiedRootPorts (s : SourceEntry y owner) (z : EdgePhases I)
    (p : OriginalFamilyParameters) {formed : s.CopyDomain I z p} {E : ℝ}
    (receipt : Receipt s z p formed E) (x : ActualFieldTuple I) :
    OccN s z p formed E × Fin 2 → CellPorts :=
  fun (r,spin) => ports x ((occupationEquiv s z p receipt).symm r,spin)

theorem occupied_root_port_readback (s : SourceEntry y owner) (z : EdgePhases I)
    (p : OriginalFamilyParameters) {formed : s.CopyDomain I z p} {E : ℝ}
    (receipt : Receipt s z p formed E) (x : ActualFieldTuple I) (i : I) (spin : Fin 2) :
    occupiedRootPorts s z p receipt x (occupationEquiv s z p receipt i,spin) =
      splitCell (fieldAt x i spin) := by
  simp only [occupiedRootPorts,Equiv.symm_apply_apply,ports]

end AASC.SMOriginalPolynomialRoles
