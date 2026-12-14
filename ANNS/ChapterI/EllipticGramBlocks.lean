module

public import ANNS.ChapterI.EllipticSmoothMatrixWeights
public import ANNS.ChapterI.EllipticDualPair

/-! # Positive matrix densities and change of frame
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology MeasureTheory
open scoped ContDiff

namespace ANNS.EllipticLocal
open SmoothFields SmoothPartials CoordinatePDE WeakJets CompactSobolev L2Translations

open scoped FourierTransform SchwartzMap RealInnerProductSpace ComplexConjugate
variable {n r m : ℕ} {A : Coefficients n r m} {x : Chart n}

abbrev Block (r : ℕ) := Fin r → Fin r → ℂ

def gramPair (D : Block r) (v w : Fiber r) : ℂ := ∑ a,conj (packMatrix r D v a) * w a

def PositiveBlock (D : Block r) : Prop := ∀ v : Fiber r,v ≠ 0 → 0 < (gramPair D v v).re

theorem gramPair_zero (D : Block r) (v : Fiber r) : gramPair D v 0 = 0 := by
  simp [gramPair]

theorem PositiveBlock.injective {D : Block r} (h : PositiveBlock D) : Injective (packMatrix r D) := by
  intro u v he
  by_contra hn
  have ht := h (u-v) (sub_ne_zero.mpr hn)
  simp [gramPair,he] at ht

theorem PositiveBlock.nonneg {D : Block r} (h : PositiveBlock D) (v : Fiber r) :
    0 ≤ (gramPair D v v).re := by
  by_cases hv : v = 0
  · simp [hv,gramPair_zero]
  exact (h v hv).le

theorem gramPair_sum {ι : Type*} [Fintype ι] (G : ι → Block r) (v w : Fiber r) :
    gramPair (∑ i,G i) v w = ∑ i,gramPair (G i) v w := by
  simp only [gramPair,map_sum,sum_apply,Finset.sum_apply,Finset.sum_mul]
  rw [Finset.sum_comm]

def pullBlock (J : ℝ) (D T : Block r) : Block r :=
  fun a b ↦ (J : ℂ) * ∑ c,conj (T c a) * ∑ d,D c d * T d b

theorem pullBlock_apply (J : ℝ) (D T : Block r) (v : Fiber r) (a : Fin r) :
    packMatrix r (pullBlock J D T) v a =
      (J : ℂ) * ∑ c,conj (T c a) * packMatrix r D (packMatrix r T v) c := by
  simp only [packMatrix_apply,pullBlock,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem gramPair_pullBlock (J : ℝ) (D T : Block r) (v w : Fiber r) :
    gramPair (pullBlock J D T) v w =
      J • gramPair D (packMatrix r T v) (packMatrix r T w) := by
  rw [Complex.real_smul]
  simp only [gramPair,pullBlock_apply,map_mul,Complex.conj_ofReal,map_sum,starRingEnd_self_apply,
    Finset.sum_mul,Finset.mul_sum]
  simp only [packMatrix_apply T,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro a _
  ring

end ANNS.EllipticLocal
