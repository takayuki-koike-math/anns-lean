module

public import ANNS.ChapterIII.UedaSmallTransition
public import ANNS.ChapterII.CechLerayComparison

/-! # ANNS III.2.204. Independence of unitary frames and representatives on a connected cover -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1850000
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

theorem vertex_constant (hc : ∀ i, IsConnected (U i : Set X))
    (v : A (GX X Torus) U 0) : ∃ u : I → Torus, v = vertices U u := by
  choose y hy using fun i => (hc i).1
  let s (i : I) := OrderedCech.point (GX X Torus).obj U v i le_rfl
  let u (i : I) := (s i).val ⟨y i,hy i⟩
  refine ⟨u,?_⟩
  funext t
  obtain ⟨i,rfl⟩ : ∃ i, t = fun _ => i := ⟨t 0,by funext k; fin_cases k; rfl⟩
  apply Subtype.ext
  funext x
  have : PreconnectedSpace (U i) := isPreconnected_iff_preconnectedSpace.mp (hc i).2
  exact IsLocallyConstant.apply_eq_of_preconnectedSpace (f := (s i).val) (s i).property
    ⟨x.val,x.property 0⟩ ⟨y i,hy i⟩

variable {a b : Edges U Torus}

theorem adjust_of_equal (hu : iSup U = ⊤) (hc : ∀ i, IsConnected (U i : Set X))
    (ha : Closed a) (hb : Closed b) (e : classOf hu a ha = classOf hu b hb) :
    ∃ u : I → Torus, adjust a u = b := by
  have h : Closed (b - a) := by unfold Closed; rw [map_sub,hb,ha,sub_self]
  have k : cl (b - a) h = 0 := by
    rw [cl_sub b a hb ha]
    exact sub_eq_zero.mpr ((degree_one_inj _ hu) e.symm)
  obtain ⟨v,hv⟩ := (cl_zero_iff _ h).mp k
  obtain ⟨u,rfl⟩ := vertex_constant hc v
  exact ⟨u,by rw [adjust,hv]; abel⟩

theorem adjust_compatible (a : Edges U Torus) (u : I → Torus) (i j : I) (x : X)
    (hi : x ∈ U i) (hj : x ∈ U j) :
    transition a i j x * UedaEstimate.point (u j) =
      UedaEstimate.point (u i) * transition (adjust a u) i j x := by
  have hn : UedaEstimate.point (u i) ≠ 0 :=
    norm_ne_zero_iff.mp ((point_norm _).trans_ne one_ne_zero)
  rw [transition,transition,adjust_value _ _ _ _ hi hj,point_add,point_sub]
  field_simp

theorem class_distance (hu : iSup U = ⊤) (hc : ∀ i, IsConnected (U i : Set X))
    (ha : Closed a) (hb : Closed b) (e : classOf hu a ha = classOf hu b hb) :
    distance U (transition a) = distance U (transition b) := by
  obtain ⟨u,rfl⟩ := adjust_of_equal hu hc ha hb e
  exact distance_invariant (fun i => UedaEstimate.point (u i))
    (fun i => point_norm _) (adjust_compatible a u)

end ANNS.ChapterIII.UedaEstimate.Cech


