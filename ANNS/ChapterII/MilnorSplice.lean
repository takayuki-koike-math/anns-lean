module

public import ANNS.ChapterII.TowerDimension

/-! # ANNS II.3.119. The short exact sequence obtained from two exact rows -/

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

variable {C B D E R H : AddCommGrpCat.{u}}

theorem splice {a : C ⟶ B} {b : B ⟶ D} {c : D ⟶ E} {d : B ⟶ R} {p : D ⟶ H}
    (hd : ExactPair a d) (hc : ExactPair b c) (hp : ExactPair (a ≫ b) p)
    [Mono b] [Epi d] [Epi c] [Epi p] :
    ∃ (i : R ⟶ H) (q : H ⟶ E) (w : i ≫ q = 0),
      (ShortComplex.mk i q w).ShortExact ∧ d ≫ i = b ≫ p ∧ p ≫ q = c := by
  obtain ⟨wd,ed⟩ := hd
  obtain ⟨wc,ec⟩ := hc
  obtain ⟨wp,ep⟩ := hp
  obtain ⟨i,hi⟩ := ed.desc' (b ≫ p) (by rw [← Category.assoc,wp])
  obtain ⟨q,hq⟩ := ep.desc' c (by rw [Category.assoc,wc,comp_zero])
  change d ≫ i = b ≫ p at hi
  change p ≫ q = c at hq
  have w : i ≫ q = 0 := by
    rw [← cancel_epi d,← Category.assoc,hi,Category.assoc,hq,wc,comp_zero]
  refine ⟨i,q,w,ShortComplex.ShortExact.mk' ?_ ?_ ?_,hi,hq⟩
  · apply (ShortComplex.ab_exact_iff _).mpr
    intro x hx
    obtain ⟨y,rfl⟩ := (AddCommGrpCat.epi_iff_surjective p).mp inferInstance x
    change q (p y) = 0 at hx
    rw [← ConcreteCategory.comp_apply,hq] at hx
    obtain ⟨z,hz⟩ := (ShortComplex.ab_exact_iff _).mp ec y hx
    change b z = y at hz
    exact ⟨d z,(ConcreteCategory.congr_hom hi z).trans (congrArg p hz)⟩
  · apply (AddCommGrpCat.mono_iff_injective i).mpr
    apply (injective_iff_map_eq_zero i.hom).mpr
    intro x hx
    obtain ⟨y,rfl⟩ := (AddCommGrpCat.epi_iff_surjective d).mp inferInstance x
    have hs : p (b y) = 0 := (ConcreteCategory.congr_hom hi y).symm.trans hx
    obtain ⟨z,hz⟩ := (ShortComplex.ab_exact_iff _).mp ep _ hs
    have he : a z = y := (AddCommGrpCat.mono_iff_injective b).mp inferInstance hz
    exact (congrArg d he).symm.trans (ConcreteCategory.congr_hom wd z)
  · exact epi_of_epi_fac hq

end Towers

end Comparison

end OrderedCech

end ANNS.ChapterII
