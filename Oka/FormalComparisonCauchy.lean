module

public import Oka.FormalComparisonReduction

/-! An adically Cauchy sequence, with arbitrary rate of convergence, determines an element of the actual mathlib completion. -/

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

theorem realize_sequence (x : ℕ → V)
    (h : ∀ n : ℕ, ∃ r : ℕ, ∀ i ≥ r, ∀ j ≥ r, x i - x j ∈ I^n • (⊤ : Submodule R V)) :
    ∃ z : AdicCompletion I V, ∀ n, ∃ r, ∀ j ≥ r, z.val n = Submodule.Quotient.mk (x j) := by
  choose r hr using h
  let a : ∀ n, V ⧸ (I^n • (⊤ : Submodule R V)) :=
    fun n => Submodule.Quotient.mk (x (r n))
  have e (n : ℕ) (j : ℕ) (hj : r n ≤ j) : a n = Submodule.Quotient.mk (x j) :=
    by rw [show a n = Submodule.Quotient.mk (x (r n)) from rfl,Submodule.Quotient.eq]; exact hr n _ le_rfl _ hj
  have t : ∀ {m n}, ∀ h : m ≤ n, AdicCompletion.transitionMap I V h (a n) = a m := by
    intro m n hmn
    rw [e n (max (r m) (r n)) (le_max_right _ _),e m _ (le_max_left _ (r n))]
    rfl
  exact ⟨⟨a,t⟩,fun n => ⟨r n,e n⟩⟩

theorem lift_power (hf : Function.Surjective f) (n : ℕ) (z : W)
    (hz : z ∈ I^n • (⊤ : Submodule R W)) :
    ∃ x, x ∈ I^n • (⊤ : Submodule R V) ∧ f x = z := by
  change z ∈ Submodule.map f (I^n • (⊤ : Submodule R V))
  rw [Submodule.map_smul'',Submodule.map_top,LinearMap.range_eq_top.mpr hf]
  exact hz
end

variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤) (p : Y) (I : Ideal (stalk S p))
variable {K L J : SheafOfModules.{0} S} (e : K ⟶ L) (d : L ⟶ J)

theorem realize (x : ℕ → G c K p)
    (h : ∀ n, ∃ r, ∀ i ≥ r, ∀ j ≥ r, InPower c p I K n (x i - x j)) :
    ∃ z : complete c K p D I, ∀ n, ∃ r, ∀ j ≥ r, Represents D c p I K z n (x j) := by
  let _ := StalkRing.ring D p
  let _ := structureAt c K p
  exact realize_sequence I x h

include D in
theorem lift_equation [Epi e] (n : ℕ) (v : G c K p)
    (h : InPower c p I L n (morph c p e v)) :
    ∃ x, InPower c p I K n x ∧ morph c p e x = morph c p e v := by
  let _ := StalkRing.ring D p
  let _ := structureAt c K p
  let _ := structureAt c L p
  exact lift_power I (linear c p e) (ComplexStalk.onto c p e) n _ h
end Oka.Grauert.FormalComparison
