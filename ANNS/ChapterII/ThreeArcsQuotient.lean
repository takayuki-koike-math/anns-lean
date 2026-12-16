module

public import ANNS.ChapterII.ThreeArcsMatrix

/-! # ANNS Exercise II.3(iii), Appendix pp.888–889. Image of the differential and non-surjectivity of refinement from the one-set cover. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.ThreeArcs

open ANNS.AlgebraicTopology Topology TopologicalComparison Comparison
attribute [local instance] has_ext
open DegreeOne unitInterval
variable {G : Type} [AddCommGroup G]

theorem exact_at_triples (a b c : G) :
    (∃ s, d (GX X G) V 0 s = triple a b c) ↔ a+b+c = 0 := by
  constructor
  · intro h
    have e : cls a b c = 0 := (cl_zero_iff _ _).mpr h
    rw [← period_cls,e,map_zero]
  · intro h
    refine ⟨zeroEquiv G ![0,a,a+b],?_⟩
    rw [matrix]
    change triple (a-0) (a+b-a) (0-(a+b)) = _
    rw [sub_zero,add_sub_cancel_left,zero_sub,eq_neg_of_add_eq_zero_left h,neg_neg]

theorem period_bijective (G : Type) [AddCommGroup G] : Function.Bijective (period G) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨u,hu,rfl⟩ := cl_surj x
    have he := cl_eq_mk _ _ hu (triple_closed _ _ _) (determined u hu)
    rw [he] at hx ⊢
    rw [cl_zero_iff,exact_at_triples,← period_cls]
    exact hx
  · exact fun a ↦ ⟨cls a 0 0,by rw [period_cls,add_zero,add_zero]⟩

def exercise_II_3_sum (G : Type) [AddCommGroup G] : Hc (GX X G) V 1 ≃+ G :=
  AddEquiv.ofBijective _ (period_bijective G)

theorem exercise_II_3_sum_apply (a b c : G) :
    exercise_II_3_sum G (cls a b c) = a+b+c := period_cls _ _ _

theorem not_surjective (G : Type) [AddCommGroup G] [Nontrivial G] :
    ¬ Function.Surjective (pullH (GX X G).obj 1 refinement) := by
  intro h
  obtain ⟨g,hg⟩ := exists_ne (0 : G)
  obtain ⟨v,hv⟩ := (exercise_II_3_sum G).surjective g
  obtain ⟨x,rfl⟩ := h v
  rw [single_one _ x,map_zero,map_zero] at hv
  exact hg hv.symm

theorem exercise_II_3_iii :
    iSup (coarse X) = ⊤ ∧ iSup V = ⊤ ∧
    ¬ Function.Surjective (pullH (GX X ℤ).obj 1 refinement) :=
  ⟨coarse_total X,total,not_surjective ℤ⟩

end ANNS.ChapterII.OrderedCech.ThreeArcs
