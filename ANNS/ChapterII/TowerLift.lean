module

public import ANNS.ChapterII.TowerLimits

/-! # ANNS II.3.119. Surjectivity on limits when the kernel is Mittag-Leffler -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII

universe u

open scoped Simplicial
open _root_.AlgebraicTopology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace OrderedCech

variable {X : TopCat.{u}} {ι κ τ : Type u}

namespace Comparison

open HomologicalComplex CategoryTheory.Abelian
attribute [local instance] has_ext
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 150000

namespace Towers

variable {S : ShortComplex (ℕᵒᵖ ⥤ AddCommGrpCat.{u})}

theorem lift_delta (s : S.ShortExact) (h : ML S.X₁) (x : Sec S.X₃)
    (hx : delta S.X₃ x = 0) : ∃ y, delta S.X₂ y = 0 ∧ pointwise S.g y = x := by
  have hs (n : ℕ) := s.map_of_exact ((CategoryTheory.evaluation _ _).obj (op n))
  have he (n : ℕ) : Epi (S.g.app (op n)) := (hs n).epi_g
  choose b hb using fun n ↦
    (AddCommGrpCat.epi_iff_surjective (S.g.app (op n))).mp (he n) (x n)
  have H : pointwise S.g b = x := funext hb
  have hz : pointwise S.g (delta S.X₂ b) = 0 := by rw [naturality,H,hx]
  choose a ha using fun n ↦ (ShortComplex.ab_exact_iff _).mp (hs n).exact
    (delta S.X₂ b n) (congrFun hz n)
  obtain ⟨c,rfl⟩ := delta_surjective _ h a
  refine ⟨b - pointwise S.f c,?_,?_⟩
  · rw [map_sub,← naturality,sub_eq_zero]
    exact (funext ha).symm
  · rw [map_sub,H,sub_eq_self]
    funext n
    exact ConcreteCategory.congr_hom (congrArg (fun f ↦ f.app (op n)) S.zero) (c n)

theorem limit_epi (s : S.ShortExact) (h : ML S.X₁) : Epi (lim.map S.g) := by
  apply (AddCommGrpCat.epi_iff_surjective _).mpr
  intro x
  obtain ⟨b,hb,e⟩ := lift_delta s h (evaluate x) (evaluate_zero x)
  obtain ⟨y,rfl⟩ := realize b hb
  refine ⟨y,Concrete.limit_ext S.X₃ _ _ ?_⟩
  intro j
  exact (ConcreteCategory.congr_hom (limMap_π S.g j) y).trans (congrFun e j.unop)

end Towers

end Comparison

end OrderedCech

end ANNS.ChapterII
