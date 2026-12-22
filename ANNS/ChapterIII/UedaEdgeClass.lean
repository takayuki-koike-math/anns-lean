module

public import ANNS.ChapterIII.UedaGaugeEstimate
public import ANNS.ChapterIII.UedaAngle
public import ANNS.ChapterII.TransitionGauge

/-! # ANNS III.2.204. The class and real coefficient maps of a locally constant cocycle -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1820000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.UedaEstimate.Cech

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200
open ANNS.ChapterII OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open Set Function
open scoped Topology
attribute [local instance] OrderedCech.has_ext
variable {X : TopCat.{0}} {I J G H : Type} [AddCommGroup G] [AddCommGroup H]
variable {U : I → Opens X} {V : J → Opens X}

abbrev Edges (U : I → Opens X) (G : Type) [AddCommGroup G] := A (GX X G) U 1
abbrev Closed (a : Edges U G) := d (GX X G) U 1 a = 0
abbrev Class (X : TopCat.{0}) (G : Type) [AddCommGroup G] := Hs (GX X G) 1
abbrev classOf (h : iSup U = ⊤) (a : Edges U G) (ha : Closed a) : Class X G :=
  kappa (GX X G) 1 h (cl a ha)

abbrev change (X : TopCat.{0}) (f : G →+ H) : GX X G ⟶ GX X H :=
  (locallyConstant X G).map (locallyConstant X H) f (fun h => IsLocallyConstant.comp h f)

abbrev onClass (X : TopCat.{0}) (f : G →+ H) : Class X G →+ Class X H :=
  Sheaf.H.map (change X f) 1

theorem change_class (h : iSup U = ⊤) (a : Edges U G) (ha : Closed a) (f : G →+ H) :
    onClass X f (classOf h a ha) =
      classOf h (cm U (change X f) 1 a) (by unfold Closed; rw [d_cm,ha,map_zero]) := by
  unfold onClass classOf
  rw [← kappa_natural,cl_cm]

theorem add_class (h : iSup U = ⊤) (a b : Edges U G) (ha : Closed a) (hb : Closed b) :
    classOf h (a + b) (by unfold Closed; rw [map_add,ha,hb,add_zero]) =
      classOf h a ha + classOf h b hb := by
  unfold classOf
  rw [cl_add a b ha hb,map_add]

theorem cohomologous (h : iSup U = ⊤) {a b : Edges U G} (ha : Closed a) (hb : Closed b)
    (v : A (GX X G) U 0) (e : d (GX X G) U 0 v = a - b) :
    classOf h a ha = classOf h b hb := by
  have h₀ : Closed (a - b) := by unfold Closed; rw [map_sub,ha,hb,sub_self]
  have eq := (cl_zero_iff (a - b) h₀).mpr ⟨v,e⟩
  rw [cl_sub a b ha hb] at eq
  exact congrArg (kappa (GX X G) 1 h) (sub_eq_zero.mp eq)

theorem refine_closed (r : OrderedCech.Refinement U V) {a : Edges U G} (ha : Closed a) :
    Closed (pull (GX X G).obj r 1 a) := by
  unfold Closed
  rw [d_pull,ha,map_zero]

theorem refine_class (r : OrderedCech.Refinement U V) (hu : iSup U = ⊤)
    (hv : iSup V = ⊤) (a : Edges U G) (ha : Closed a) :
    classOf hv (pull (GX X G).obj r 1 a) (refine_closed r ha) = classOf hu a ha := by
  unfold classOf
  rw [← cl_pull r a ha,kappa_refine]

theorem refine_value (r : OrderedCech.Refinement U V) (a : Edges U G)
    (i j : J) (x : X) (hi : x ∈ V i) (hj : x ∈ V j) :
    Transition.value (pull (GX X G).obj r 1 a) i j x =
      Transition.value a (r.index i) (r.index j) x := by
  let y : ↥(V i ⊓ V j) := ⟨x,hi,hj⟩
  rw [Transition.value_edge _ i j inf_le_left inf_le_right y,
    Transition.value_edge _ (r.index i) (r.index j) (inf_le_left.trans (r.le i))
      (inf_le_right.trans (r.le j)) y,edge_pull]

def transition (a : Edges U Torus) (i j : I) (x : X) : ℂ :=
  UedaEstimate.point (Transition.value a i j x)

theorem unitary (a : Edges U Torus) : Unitary U (transition a) :=
  fun _ _ _ _ _ => point_norm _

end ANNS.ChapterIII.UedaEstimate.Cech
