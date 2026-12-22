module

public import ANNS.ChapterIII.EllipticVariationPartition

/-! # ANNS Exercise III.1. Local lifts, smooth gluing and a holomorphic obstruction -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function Metric TopologicalSpace
open scoped Classical Topology ContDiff
namespace ANNS.ChapterIII.EllipticVariation

open ComplexGeometry ComplexTangent ANNS
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5600

local instance : Fact (0 < (1:ℝ)) := ⟨by norm_num⟩

variable {u v : Pair} {t z : ℂ}

variable {x y w : Total} {p q : Torus} {a : H 2}

open AnalyticGeometry.Adjunction HolBundle HolBundle.Presentation
open scoped Manifold

attribute [local instance] charts

theorem glued_lift {c : ℂ} (hc : c ≠ 0) :
    ∃ W : Opens base,center ∈ W ∧ ∃ K : Set Total,IsCompact K ∧
      (inverse W : Set Total) ⊆ K ∧ ∃ P : Weights K,(∀ i x,0 ≤ P.weight i x) ∧
        TX.data.IsSmoothSection (inverse W) (fun x => glue P c x.val) ∧
        (∀ x ∈ inverse W,push x (glue P c x) = direction c (project x)) ∧
        ∃ x ∈ project ⁻¹' {center},¬TX.data.Good (glue P c) x := by
  obtain ⟨W,hW,K,hK,h,P,hP⟩ := choose_weights
  refine ⟨W,hW,K,hK,h,P,hP,smooth_section P c _,fun _ hx => push_glue P c (h hx),
    glue_obstruction P c (fun x hx => h ?_) hc⟩
  change project x = center at hx
  change project x ∈ W
  rwa [hx]

/-- The conclusion without a holomorphic lift holds over *every* base
neighborhood of the square torus, including after any shrinking. -/
theorem exercise_3_1 :
    IsComplexManifold surface.object ∧ IsComplexManifold parameter.object ∧
    IsProperMap project ∧ Surjective project ∧ surface.Regular parameter project ∧
    (∀ x,Surjective (push x)) ∧ (∀ t,TB.data.Good (direction 1) t) ∧
    (∀ x : Total,∃ U : Opens Total,x ∈ U ∧ ∃ s : ∀ z,TX.V z,
      ∀ y ∈ U,TX.data.Good s y ∧ push y (s y) = direction 1 (project y)) ∧
    (∃ W : Opens base,center ∈ W ∧ ∃ s : ∀ x,TX.V x,
      TX.data.IsSmoothSection (inverse W) (fun x => s x.val) ∧
      (∀ x ∈ inverse W,push x (s x) = direction 1 (project x)) ∧
      ∃ x ∈ project ⁻¹' {center},¬TX.data.Good s x) ∧
    (∀ W : Opens base,center ∈ W →
      ¬ ∃ s : ∀ x : inverse W,TX.V x.val,TX.data.IsSection (inverse W) s ∧
        ∀ x : inverse W,push x.val (s x) = direction 1 (project x.val)) := by
  obtain ⟨W,hW,_,_,_,P,_,d,l,e⟩ := glued_lift one_ne_zero
  exact ⟨surface.manifold,parameter.manifold,proper,onto,regular,submersion,direction_good 1,
    fun x => local_lift x 1,⟨W,hW,glue P 1,d,l,e⟩,no_full_preimage⟩

end ANNS.ChapterIII.EllipticVariation
