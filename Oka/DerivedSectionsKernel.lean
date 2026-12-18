module

public import Oka.DerivedSectionsCycles

/-! The kernel of the cycle projection is the group of boundaries at every degree, including zero. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.DerivedSections
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf Cartan Resolution HomologicalComplex InjectiveResolution
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {M N : SheafOfModules.{0} R} (U : Opens X)
variable (a : M ⟶ N) (I : InjectiveResolution M) (J : InjectiveResolution N) (q : ℕ)

variable {Λ : Type} [Ring Λ]

theorem projection (C : ShortComplex (ModuleCat.{0} Λ)) {P : ModuleCat.{0} Λ}
    (r : P ⟶ C.X₂) (e : r ≫ C.g = 0) (x : P) :
    (C.liftCycles _ e ≫ C.homologyπ) x = 0 ↔ ∃ y, C.f y = r x := by
  let D := ShortComplex.mk C.toCycles C.homologyπ C.toCycles_comp_homologyπ
  have he : D.Exact := ShortComplex.exact_of_g_is_cokernel _ C.homologyIsCokernel
  have h (y : C.X₁) :
      C.toCycles y = C.liftCycles r e x ↔ C.f y = r x := by
    rw [← ((ModuleCat.mono_iff_injective C.iCycles).mp inferInstance).eq_iff]
    rw [← ConcreteCategory.comp_apply,C.toCycles_i,← ConcreteCategory.comp_apply,C.liftCycles_i]
  constructor
  · intro z
    obtain ⟨y,hy⟩ := D.moduleCat_exact_iff.mp he (C.liftCycles r e x) z
    exact ⟨y,(h y).mp hy⟩
  · rintro ⟨y,hy⟩
    change C.homologyπ (C.liftCycles r e x) = _
    rw [← (h y).mpr hy,← ConcreteCategory.comp_apply,C.toCycles_comp_homologyπ]
    rfl

theorem kernel (x : Sec (syz I q) U) :
    π U I q x = 0 ↔ Cech.Boundary I q x := by
  rw [π,projection]
  cases q with
  | zero =>
    change (∃ y, (sc U I 0).f y = arrow U I 0 x) ↔ x = 0
    have e : (sc U I 0).f = 0 := (K U I).shape 0 0 (by simp)
    rw [e]
    constructor
    · rintro ⟨y,h⟩
      apply Cech.inj (inc_mono I 0) U
      rw [map_zero]
      exact h.symm
    · rintro rfl
      exact ⟨0,by rw [map_zero,map_zero]⟩
  | succ q =>
    change (∃ y, action (Resolution.d I q) U y = action (inc I (q+1)) U x) ↔
      ∃ y, action (proj I q) U y = x
    constructor
    · rintro ⟨y,hy⟩
      refine ⟨y,Cech.inj (inc_mono I _) U ?_⟩
      rw [action_comp,proj_inc,hy]
    · rintro ⟨y,hy⟩
      exact ⟨y,by rw [← proj_inc,← action_comp,hy]⟩
end Oka.Grauert.DerivedSections
