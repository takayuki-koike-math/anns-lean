module

public import ANNS.ChapterII.LerayFactorization
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! # ANNS II.3.101–102. Passing the two bottom maps through the first coboundaries -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace ANNS.ChapterII

universe u v w z r

namespace LerayFive

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable {R : Type r} [Ring R] {W A B₀ Z M K N : ModuleCat.{r} R}

theorem lift_exact {a : A ⟶ B₀} {b : B₀ ⟶ Z} (h : ExactPair a b) (x : B₀)
    (hx : b x = 0) : ∃ y : A, a y = x := by
  obtain ⟨_,e⟩ := h
  exact (ShortComplex.moduleCat_exact_iff _).mp e x hx

theorem splice {a : W ⟶ B₀} {p : B₀ ⟶ A} {i : B₀ ⟶ Z}
    {q : Z ⟶ M} {d : Z ⟶ K} [Epi p] [Mono i] [Epi q]
    (hp : ExactPair a p) (hq : ExactPair (a ≫ i) q) (hd : ExactPair i d) :
    ∃ (u : A ⟶ M) (v : M ⟶ K), p ≫ u = i ≫ q ∧ q ≫ v = d ∧ Mono u ∧ ExactPair u v := by
  let L := ShortComplex.mk a p hp.choose
  let T := ShortComplex.mk (a ≫ i) q hq.choose
  have el : L.Exact := hp.choose_spec
  have et : T.Exact := hq.choose_spec
  have : Epi L.g := ‹Epi p›
  have : Epi T.g := ‹Epi q›
  have e : L.f ≫ i ≫ q = 0 := by rw [← Category.assoc]; exact hq.choose
  have h : T.f ≫ d = 0 := by
    change (a ≫ i) ≫ d = 0
    rw [Category.assoc,hd.choose,comp_zero]
  let u := el.desc (i ≫ q) e
  let v := et.desc d h
  have hu : p ≫ u = i ≫ q := el.g_desc _ _
  have hv : q ≫ v = d := et.g_desc _ _

  have hzero : u ≫ v = 0 := by
    rw [← cancel_epi p,← Category.assoc,hu,Category.assoc,hv,hd.choose,comp_zero]
  refine ⟨u,v,hu,hv,?_,hzero,?_⟩
  · apply (ModuleCat.mono_iff_injective _).mpr
    apply (injective_iff_map_eq_zero u.hom).mpr
    intro x hx
    obtain ⟨y,rfl⟩ := (ModuleCat.epi_iff_surjective p).mp inferInstance x
    have eq : q (i y) = 0 := (ConcreteCategory.congr_hom hu.symm y).trans hx
    obtain ⟨w,hw⟩ := lift_exact hq _ eq
    have hw' : a w = y := (ModuleCat.mono_iff_injective i).mp inferInstance hw
    rw [← hw']
    exact ConcreteCategory.congr_hom hp.choose w
  · apply (ShortComplex.moduleCat_exact_iff _).mpr
    intro x hx
    obtain ⟨z,rfl⟩ := (ModuleCat.epi_iff_surjective q).mp inferInstance x
    have hz : d z = 0 := (ConcreteCategory.congr_hom hv.symm z).trans hx
    obtain ⟨y,rfl⟩ := lift_exact hd z hz
    exact ⟨p y,ConcreteCategory.congr_hom hu y⟩

end LerayFive

end ANNS.ChapterII
