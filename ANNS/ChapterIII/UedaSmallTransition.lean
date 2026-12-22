module

public import ANNS.ChapterIII.UedaRealLift

/-! # ANNS III.2.204. A controlled real lift of the sheaf cohomology class after changing frames -/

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

variable {a : Edges U Torus} {B : ℝ}

def Small (a : Edges U ℝ) (B : ℝ) : Prop :=
  ∀ i j x, x ∈ U i → x ∈ U j → |Transition.value a i j x| ≤ B

theorem adjust_norm (a : Edges U Torus) (u : I → Torus)
    (i j : I) (x : X) (hi : x ∈ U i) (hj : x ∈ U j) :
    ‖transition (adjust a u) i j x - 1‖ =
      ‖transition a i j x * UedaEstimate.point (u j) - UedaEstimate.point (u i)‖ := by
  have h : UedaEstimate.point (u i) ≠ 0 :=
    norm_ne_zero_iff.mp ((point_norm _).trans_ne one_ne_zero)
  rw [transition,adjust_value u i j x hi hj,point_add,point_sub,← mul_div_assoc,
    div_sub_one h,norm_div,point_norm,div_one]
  rfl

theorem small_transition (h : iSup U = ⊤) (ha : Closed a)
    (d : GaugeBound U (transition a) B) (hb : B ≤ 1) :
    ∃ (b : Edges U ℝ) (k : Closed b),
      onClass X turn (classOf h b k) = classOf h a ha ∧ Small b (B / 4) := by
  obtain ⟨_,g,hg,e⟩ := d
  let u (i : I) : Torus := Additive.ofMul (⟨g i,mem_sphere_zero_iff_norm.mpr (hg i)⟩ : Circle)
  have hn (i j : I) (x : X) (hi : x ∈ U i) (hj : x ∈ U j) :
      ‖transition (adjust a u) i j x - 1‖ ≤ B := by
    rw [adjust_norm a u i j x hi hj]
    exact e i j x hi hj
  have k := lift_closed (adjust_closed ha u) (fun i j x hi hj => (hn i j x hi hj).trans hb)
  refine ⟨_,k,(lift_class h (adjust_closed ha u) k).trans (adjust_class h ha u),?_⟩
  intro i j x hi hj
  rw [lift_value _ _ _ _ hi hj]
  have q := (angle_bound (Transition.value (adjust a u) i j x)).trans (hn i j x hi hj)
  linarith

def coverRefinement {D : ComplexGeometry.Atlas X} (Q : UedaEstimate.Refinement D U) :
    OrderedCech.Refinement U Q.patch := ⟨Q.tag,Q.inside⟩

theorem cover_total {D : ComplexGeometry.Atlas X} (Q : UedaEstimate.Refinement D U) :
    iSup Q.patch = ⊤ := top_unique fun x _ => Opens.mem_iSup.mpr (Q.covers x)

theorem gauge_refine {D : ComplexGeometry.Atlas X} (Q : UedaEstimate.Refinement D U)
    (d : GaugeBound Q.patch (Q.pull (transition a)) B) :
    GaugeBound Q.patch (transition (pull (GX X Torus).obj (coverRefinement Q) 1 a)) B := by
  obtain ⟨hb,u,hu,e⟩ := d
  refine ⟨hb,u,hu,fun i j x hi hj => ?_⟩
  rw [transition,refine_value _ _ i j x hi hj]
  exact e i j x hi hj

theorem lift_on_refinement {D : ComplexGeometry.Atlas X} (Q : UedaEstimate.Refinement D U)
    (h : iSup U = ⊤) (ha : Closed a)
    (d : GaugeBound Q.patch (Q.pull (transition a)) B) (hb : B ≤ 1) :
    ∃ (b : Edges Q.patch ℝ) (k : Closed b),
      onClass X turn (classOf (cover_total Q) b k) = classOf h a ha ∧ Small b (B / 4) := by
  obtain ⟨b,k,e,l⟩ := small_transition (cover_total Q) (refine_closed (coverRefinement Q) ha)
    (gauge_refine Q d) hb
  exact ⟨b,k,e.trans (refine_class _ _ _ _ _),l⟩

end ANNS.ChapterIII.UedaEstimate.Cech
