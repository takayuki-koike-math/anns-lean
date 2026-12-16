module

public import ANNS.ChapterIII.HardySphere
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-! # ANNS III.1, pp.360–361. Monomial orthogonality on the Euclidean sphere -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

namespace ANNS.ChapterIII.Hardy

open Filter Set Metric
open scoped Topology NNReal Classical
open MeasureTheory
open scoped RealInnerProductSpace ComplexConjugate Pointwise
variable {ι : Type} [Fintype ι]

def diagonal (c : ι → ℂ) (hc : ∀ i, ‖c i‖ = 1) : UnitaryMap ι where
  toFun x := WithLp.toLp 2 fun i ↦ c i * x i
  invFun y := WithLp.toLp 2 fun i ↦ (c i)⁻¹ * y i
  left_inv x := by
    ext i
    exact inv_mul_cancel_left₀ (norm_ne_zero_iff.mp (by rw [hc];exact one_ne_zero)) (x i)
  right_inv y := by
    ext i
    exact mul_inv_cancel_left₀ (norm_ne_zero_iff.mp (by rw [hc];exact one_ne_zero)) (y i)
  map_add' x y := by
    ext i
    exact mul_add (c i) (x i) (y i)
  map_smul' a x := by
    ext i
    exact mul_left_comm (c i) a (x i)
  norm_map' x := by
    simp [EuclideanSpace.norm_eq,hc]

theorem exists_phase {k l : ℕ} (h : k ≠ l) : ∃ c : ℂ, ‖c‖ = 1 ∧ c ^ k ≠ c ^ l := by
  have hn := Nat.succ_ne_zero (k+l)
  have hp := Complex.isPrimitiveRoot_exp _ hn
  exact ⟨_,hp.norm'_eq_one hn,fun e ↦ h (hp.pow_inj (by omega) (by omega) e)⟩

/-- Multi-index monomials use functions on the finite coordinate set. -/
def mono (a : ι → ℕ) (x : W ι) : ℂ := ∏ i, x i ^ a i

theorem mono_continuous (a : ι → ℕ) : Continuous (mono a) := by
  unfold mono
  fun_prop

theorem mono_smul (a : ι → ℕ) (c : ℂ) (x : W ι) :
    mono a (c • x) = c ^ (∑ i, a i) * mono a x := by
  simp [mono,mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]

theorem mono_diagonal (a : ι → ℕ) (j : ι) (c : ℂ) (hc : ‖c‖ = 1) (x : W ι) :
    mono a (diagonal (fun i ↦ if i = j then c else 1)
      (by intro i; split <;> simp [hc]) x) = c ^ a j * mono a x := by
  change (∏ i, ((if i = j then c else 1) * x i) ^ a i) = _
  simp only [mul_pow,Finset.prod_mul_distrib,mono]
  congr 1
  rw [Finset.prod_eq_single j] <;> simp_all

theorem mono_orthogonal {a b : ι → ℕ} (hab : a ≠ b) :
    (∫ z : S ι, mono a z * conj (mono b z) ∂area ι) = 0 := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hab
  obtain ⟨c,hc,hne⟩ := exists_phase hj
  let L := diagonal (fun i ↦ if i = j then c else 1)
    (by intro i; split <;> simp [hc])
  let I := ∫ z : S ι, mono a z * conj (mono b z) ∂area ι
  have he : c ^ a j * conj (c ^ b j) * I = I := by
    unfold I
    rw [← integral_const_mul]
    refine Eq.trans ?_ (integral_rotate L (fun z ↦ mono a z * conj (mono b z)))
    apply integral_congr_ae
    filter_upwards with z
    dsimp only [rotate_apply,L]
    rw [mono_diagonal _ _ _ hc,mono_diagonal _ _ _ hc,map_mul]
    ring
  have hn : c ^ a j * conj (c ^ b j) ≠ 1 := by
    intro e
    apply hne
    have h1 : conj (c ^ b j) * c ^ b j = 1 := by
      rw [Complex.conj_mul',norm_pow,hc]
      simp
    exact (mul_one _).symm.trans (by rw [← h1,← mul_assoc,e,one_mul])
  exact (mul_eq_zero.mp (show (c ^ a j * conj (c ^ b j) - 1) * I = 0 by
    rw [sub_mul,one_mul,he,sub_self])).resolve_left (sub_ne_zero.mpr hn)

end ANNS.ChapterIII.Hardy
