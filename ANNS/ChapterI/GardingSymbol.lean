module

public import ANNS.ChapterI.EllipticDualEstimate
public import ANNS.ChapterI.EllipticGramBlocks

/-! # Positive principal quadratic forms in real cotangent directions

The angular Fourier unit includes the sign for even order. Positivity is only needed pointwise at the freezing center.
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
variable {n r m : ℕ} {A : Coefficients n r (2*m)} {x : Chart n}

def strongValue (A : Coefficients n r (2*m)) (x ξ : Chart n) (v : Fiber r) : ℝ :=
  (∑ a,conj (v a) * (angularUnit ^ (2*m) * symbol A x (realCovector ξ) v a)).re

def StrongAt (A : Coefficients n r (2*m)) (x : Chart n) : Prop :=
  ∀ ξ : Chart n, ξ ≠ 0 → ∀ v : Fiber r, v ≠ 0 → 0 < strongValue A x ξ v

theorem strong_continuous (A : Coefficients n r (2*m)) (x : Chart n) :
    Continuous (fun z : Chart n × Fiber r ↦ strongValue A x z.1 z.2) := by
  unfold strongValue
  apply Complex.continuous_re.comp
  apply continuous_finsetSum
  intro a _
  exact (Complex.continuous_conj.comp ((continuous_apply a).comp continuous_snd)).mul
    (continuous_const.mul ((continuous_apply a).comp (symbol_continuous A x)))

theorem strong_unit (h : StrongAt A x) :
    ∃ D : ℝ, 0 < D ∧ ∀ (ξ : Chart n) (v : Fiber r),
      ‖ξ‖ = 1 → ‖v‖ = 1 → 1 ≤ D * strongValue A x ξ v := by
  let K := Metric.sphere (0 : Fin n → ℝ) 1 ×ˢ Metric.sphere (0 : Fin r → ℂ) 1
  have hK : IsCompact K := (isCompact_sphere _ _).prod (isCompact_sphere _ _)
  let F := fun z : (Fin n → ℝ) × (Fin r → ℂ) ↦ strongValue A x z.1 z.2
  have hp : ∀ z ∈ K, 0 < F z := by
    rintro ⟨ξ,v⟩ ⟨hξ,hv⟩
    simp only [Metric.mem_sphere,dist_zero_right] at hξ hv
    have hn : ξ ≠ 0 := by intro he; simp [he] at hξ
    apply h ξ hn v
    intro hz
    simp [hz] at hv
  have hc : ContinuousOn (fun z ↦ (F z)⁻¹) K :=
    (strong_continuous A x).continuousOn.inv₀ (fun z hz ↦ (hp z hz).ne')
  obtain ⟨D,hD⟩ := hK.exists_bound_of_continuousOn hc
  refine ⟨|D|+1,by positivity,?_⟩
  intro ξ v hξ hv
  have hz : (ξ,v) ∈ K := by simp [K,hξ,hv]
  have hh := hD _ hz
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (hp _ hz).le)] at hh
  exact (inv_le_iff_one_le_mul₀ (hp _ hz)).mp
    (hh.trans (by linarith [le_abs_self D]))


theorem strong_rescale (A : Coefficients n r (2*m)) (x ξ : Chart n) (v : Fiber r)
    (a b : ℝ) :
    strongValue A x (a • ξ) ((b : ℂ) • v) =
      a ^ (2*m) * b ^ 2 * strongValue A x ξ v := by
  unfold strongValue
  rw [← Complex.re_ofReal_mul,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_pow,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [realCovector_smul,symbol_homogeneous,map_smul]
  simp only [Pi.smul_apply,smul_eq_mul,map_mul,Complex.conj_ofReal]
  ring

end ANNS.EllipticLocal
