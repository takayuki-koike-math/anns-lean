module

public import ANNS.ChapterIII.UnitaryLineClasses
public import ANNS.ChapterIII.UedaSectionCochains
public import ANNS.ChapterIII.UedaEdgeClass

/-! # ANNS III.2.204. The unitary transition class of a framing in the Picard group -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.UedaEstimate.Bundle

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6400
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open Descent Descent.Frame OrderedCech OrderedCech.Comparison
open Set Function
open scoped Topology
attribute [local instance] OrderedCech.has_ext
open ComplexGeometry ComplexGeometry.AnalyticGeometry
open Potentials.FlatLines
open ANNS.ChapterIII.UedaEstimate.Cech
variable {R : LocRingSpC} {M : Modules.Mod R.space.toRingedSpace} {J : Type}
variable {U : J → Opens R.space} {V W Z : Opens R.space}
variable {a : Edges (X := R.space.toTopCat) U Torus}
variable (b : ∀ i, Frame M (U i))

def packed (hu : iSup U = ⊤) : Framing M := ⟨J,U,hu,b⟩

/-- The actual transition in the sheaf of units is the image of the given locally
constant unitary transition. This is an equality on sections, before evaluation. -/
def Presents (hu : iSup U = ⊤) (a : Edges (X := R.space.toTopCat) U Torus) : Prop :=
  cm U (inclusion R) 1 a = (packed b hu).a

theorem Presents.closed {b : ∀ i, Frame M (U i)} {hu : iSup U = ⊤}
    (p : Presents b hu a) : Closed a := by
  apply cm_injective R U 2
  rw [map_zero,← d_cm,show cm U (inclusion R) 1 a = _ from p]
  exact (packed b hu).closed

theorem presentation_value (hu : iSup U = ⊤) (p : Presents b hu a) (i j : J)
    (x : ↥(U i ⊓ U j)) :
    R.value x (factor b i j) = transition a i j x.val := by
  let W := U i ⊓ U j
  have hi : W ≤ U i := inf_le_left
  have hj : W ≤ U j := inf_le_right
  let q := edge (loc R).obj U a i j hi hj
  have he : (inclusion R).hom.app (op W) q =
      edge (hol R).obj U (packed b hu).a i j hi hj := by
    rw [← show cm U (inclusion R) 1 a = (packed b hu).a from p]
    exact ConcreteCategory.congr_hom ((inclusion R).hom.naturality
      (homOfLE (show W ≤ meet U ![i,j] from fun _ hx k => by
        fin_cases k
        · exact hi hx
        exact hj hx)).op) (a ![i,j])
  have h := congrArg (fun z => valAt R z x) he
  rw [valAt_inclusion] at h
  rw [transition,Transition.value_edge a i j hi hj x]
  exact (h.trans (congrArg (fun z : UnitSec R W => valAt R z x)
    ((packed b hu).edge_a i j hi hj))).symm

theorem presentation_picard (hu : iSup U = ⊤) (p : Presents b hu a)
    (hM : Modules.Invertible M) :
    sheafI R (classOf hu a p.closed) = lineClass M hM := by
  apply (remark_3_104 _).injective
  apply (comparison (R := R) (hol R)).injective
  change globalMap (hol R) 1 (remark_3_104 _ (sheafI R (classOf hu a p.closed))) =
    globalMap (hol R) 1 (remark_3_104 _ (lineClass M hM))
  rw [sheafI_map,remark_3_104_apply hM (packed b hu)]
  change Sheaf.H.map (inclusion R) 1 (kappa (loc R) 1 hu (Comparison.cl a p.closed)) =
    globalMap (hol R) 1 (leg (hol R).obj 1 hu
      (Comparison.cl (packed b hu).a (packed b hu).closed))
  rw [global_apply,← kappa_natural,cl_cm]
  exact congrArg (kappa (hol R) 1 hu) (cl_eq_mk _ _ _ _ p)

theorem structure_presents (u : SpaceBundle.Flat.Structure R M 1) :
    ∃ a : Edges (X := R.space.toTopCat) u.frames.U Torus,
      Presents u.frames.line.frame u.frames.cover a := by
  obtain ⟨a,_,ha⟩ := lift_frames u
  exact ⟨a,ha⟩

end ANNS.ChapterIII.UedaEstimate.Bundle
