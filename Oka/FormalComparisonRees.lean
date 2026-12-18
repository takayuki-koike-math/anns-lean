module

public import Oka.FormalComparisonExact

/-! The Artin–Rees correction for a stalk map. A single additive loss works at every requested order. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FormalComparison
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk StalkRing StalkModule FormalLifts


section
variable {R : Type} [CommRing R] (I : Ideal R)
variable {V W Z : Type} [AddCommGroup V] [AddCommGroup W] [AddCommGroup Z]
variable [Module R V] [Module R W] [Module R Z]
variable (f : V →ₗ[R] W) (g : W →ₗ[R] Z)

theorem correction [IsNoetherianRing R] [Module.Finite R W] :
    ∃ k : ℕ, ∀ j ≥ k, ∀ n : ℕ, ∀ v : V, f v ∈ I^(j+n) • (⊤ : Submodule R W) →
      ∃ x : V, f x = 0 ∧ v - x ∈ I^n • (⊤ : Submodule R V) := by
  obtain ⟨k,hk⟩ := Ideal.exists_pow_inf_eq_pow_smul I f.range
  refine ⟨k,fun j hj n v hv => ?_⟩
  have m : f v ∈ I^(j+n) • (⊤ : Submodule R W) ⊓ f.range := ⟨hv,⟨v,rfl⟩⟩
  rw [hk (j+n) (by omega)] at m
  have l : f v ∈ Submodule.map f (I^n • (⊤ : Submodule R V)) := by
    rw [Submodule.map_smul'',Submodule.map_top]
    exact Submodule.smul_mono (Ideal.pow_le_pow_right (show n ≤ j + n - k by omega)) inf_le_right m
  obtain ⟨y,hy,h⟩ := l
  exact ⟨v-y,by rw [map_sub,h,sub_self],by rw [sub_sub_cancel]; exact hy⟩
end

variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤) (p : Y) (I : Ideal (stalk S p))
variable {K L J : SheafOfModules.{0} S} (e : K ⟶ L) (d : L ⟶ J)

include D in
theorem germ_correction (b : Atlas B) (h : L.IsFiniteType) :
    ∃ k : ℕ, ∀ j ≥ k, ∀ n : ℕ, ∀ v : G c K p, InPower c p I L (j+n) (morph c p e v) →
      ∃ x, morph c p e x = 0 ∧ InPower c p I K n (v - x) := by
  let _ := StalkRing.ring D p
  let _ := structureAt c K p
  let _ := structureAt c L p
  have := StalkRing.noetherian D b p
  have := StalkModule.finite c L p h
  exact correction I (linear c p e)
end Oka.Grauert.FormalComparison
