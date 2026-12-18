module

public import Oka.HilbertSamuelQuotients

/-! Comparison of filtrations using a power containment modulo the annihilator. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.HilbertSamuel
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 240000
variable {R V W U T : Type} [CommRing R] [Module ℂ R]
variable [AddCommGroup V] [Module R V] [Module ℂ V] [IsScalarTower ℂ R V]
variable [AddCommGroup W] [Module R W] [Module ℂ W] [IsScalarTower ℂ R W]
variable [AddCommGroup U] [Module R U] [Module ℂ U] [IsScalarTower ℂ R U]
variable [AddCommGroup T] [Module R T] [Module ℂ T] [IsScalarTower ℂ R T]
variable {I J : Ideal R} {d k n : ℕ}

omit [Module ℂ R] [Module ℂ V] [IsScalarTower ℂ R V] in
theorem power_smul (l : I • (⊤ : Submodule R V) ≤ J • (⊤ : Submodule R V)) (n : ℕ) :
    I ^ n • (⊤ : Submodule R V) ≤ J ^ n • (⊤ : Submodule R V) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' I,pow_succ J,Submodule.mul_smul,Submodule.mul_smul]
    apply le_trans (Submodule.smul_mono le_rfl ih)
    rw [← Submodule.mul_smul,mul_comm I,Submodule.mul_smul]
    exact Submodule.smul_mono le_rfl l

theorem cofinal (l : I ^ k ≤ J ⊔ Module.annihilator R V) (n : ℕ) :
    adic I V (k*n) ≤ adic J V n := by
  have t : I ^ k • (⊤ : Submodule R V) ≤ J • (⊤ : Submodule R V) := by
    apply le_trans (Submodule.smul_mono l le_rfl)
    rw [Submodule.sup_smul,sup_le_iff]
    refine ⟨le_rfl,Submodule.smul_le.mpr fun r h v _ => ?_⟩
    rw [Module.mem_annihilator.mp h v]
    exact Submodule.zero_mem _
  unfold adic
  rw [pow_mul]
  exact fun _ h => power_smul t n h

theorem FiniteBlocks.cofinal (h : FiniteBlocks I V)
    (l : I ^ k ≤ J ⊔ Module.annihilator R V) : FiniteBlocks J V := by
  intro n
  let _ := h (k*(n+1))
  have u : adic I V (k*(n+1)+1) ≤ adic J V (n+1) :=
    (order_reverse I (Nat.le_succ _)).trans (HilbertSamuel.cofinal l _)
  exact Module.Finite.of_surjective (Submodule.factor u) (Submodule.factor_surjective u)

theorem numbers_le (h : FiniteBlocks I V) (l : I ≤ J) : numbers J V ≤ numbers I V := by
  intro n
  let _ := h n
  have u : adic I V (n+1) ≤ adic J V (n+1) :=
    fun _ t => power_smul (Submodule.smul_mono l (le_refl (⊤ : Submodule R V))) _ t
  exact LinearMap.finrank_le_finrank_of_surjective (Submodule.factor_surjective u)
end Oka.Grauert.HilbertSamuel
