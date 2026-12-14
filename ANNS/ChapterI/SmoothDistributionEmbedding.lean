module

public import ANNS.ChapterI.SmoothIntegralPairing

/-! # The complete setup of ANNS I.6.50 and Mini-Exercise I.6.51(i)

The regular-distribution embedding is injective and strongly continuous.
Its differential intertwines with distributional differentiation. The
standard stages [-n-1,n+1] form a genuine compact exhaustion.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology MeasureTheory
open scoped ContDiff Distributions

namespace ANNS.Distribution.RealLine

variable (K : ANNS.SmoothFunctions.CompactCover (univ : Set ℝ))

theorem integrable_mul_test {f : ℝ → ℂ} (hf : LocallyIntegrable f volume) (φ : Tests) :
    Integrable (fun x ↦ f x * φ x) := by
  simpa only [ContinuousLinearMap.mul_apply', mul_comm] using
    TestFunction.integrable_bilin (ContinuousLinearMap.mul ℂ ℂ) (hf.locallyIntegrableOn _) φ

/-- The integral pairing as an algebraic map into the continuous dual. -/
def smoothRegularLM : ANNS.SmoothFunctions.Space isOpen_univ K →ₗ[ℂ] Space where
  toFun f := regular f.val (ANNS.SmoothFunctions.contDiff_real K f).continuous.locallyIntegrable
  map_add' f g := by
    ext φ
    change regular _ _ φ = regular _ _ φ + regular _ _ φ
    simp only [regular_apply]
    change (∫ x, (f.val x + g.val x) * φ x) = _
    simp_rw [add_mul]
    exact integral_add
      (integrable_mul_test (ANNS.SmoothFunctions.contDiff_real K f).continuous.locallyIntegrable φ)
      (integrable_mul_test (ANNS.SmoothFunctions.contDiff_real K g).continuous.locallyIntegrable φ)
  map_smul' c f := by
    ext φ
    change regular _ _ φ = c • regular _ _ φ
    simp only [regular_apply]
    change (∫ x, (c * f.val x) * φ x) = c * ∫ x, f.val x * φ x
    simp only [mul_assoc, integral_const_mul]

theorem smoothRegularLM_apply (f : ANNS.SmoothFunctions.Space isOpen_univ K) (φ : Tests) :
    smoothRegularLM K f φ = ∫ x, f.val x * φ x :=
  regular_apply f.val (ANNS.SmoothFunctions.contDiff_real K f).continuous.locallyIntegrable φ

def smoothPairingB : ANNS.SmoothFunctions.Space isOpen_univ K →ₗ[ℂ] Tests →ₗ[ℂ] ℂ :=
  (ContinuousLinearMap.coeLM ℂ).comp (smoothRegularLM K)

theorem smoothPairingB_continuous_stage (j : ℕ) :
    Continuous (fun p : ANNS.SmoothFunctions.Space isOpen_univ K × complexStage (K.sets j) ↦
      smoothPairingB K p.1 p.2.val) := by
  exact (integral_pairing_continuous_stage K j).congr (fun p ↦
    (smoothRegularLM_apply K p.1 p.2.val).symm)

variable (hK : K.CoversLocally) (hm : Monotone K.sets)

/-- The integral embedding is continuous for the strong dual topology. -/
def smoothEmbedding : ANNS.SmoothFunctions.Space isOpen_univ K →L[ℂ] Space :=
  ANNS.Distribution.strongPairing (fun j ↦ complexStage (K.sets j)) (smoothPairingB K)
    (smoothPairingB_continuous_stage K)
    (ANNS.TestFunctions.stages_isFinal ⊤ K hK hm)
    (fun _ _ h _ hf x hx ↦ hf x (fun hx' ↦ hx (hm h hx')))
    (ANNS.TestFunctions.stages_cover ⊤ K hK hm)
    (fun j ↦ ANNS.TestFunctions.stage_closed ⊤ (K.sets j))

theorem smoothEmbedding_eq_regular (f : ANNS.SmoothFunctions.Space isOpen_univ K) :
    smoothEmbedding K hK hm f =
      regular f.val (ANNS.SmoothFunctions.contDiff_real K f).continuous.locallyIntegrable := by
  ext φ
  rfl

/-- The integral pairing is nondegenerate in its smooth-function argument. -/
theorem smoothEmbedding_injective : Injective (smoothEmbedding K hK hm) := by
  intro f g h
  apply Subtype.ext
  apply regular_continuous_injective
    (ANNS.SmoothFunctions.contDiff_real K f).continuous
    (ANNS.SmoothFunctions.contDiff_real K g).continuous
  simpa only [smoothEmbedding_eq_regular] using h

/-- The commuting diagram in I.6.50, for the actual topologies on both spaces. -/
theorem derivative_smoothEmbedding :
    derivative.comp (smoothEmbedding K hK hm) =
      (smoothEmbedding K hK hm).comp (ANNS.SmoothFunctions.realDeriv K) := by
  ext f φ
  change derivative (smoothEmbedding K hK hm f) φ =
    smoothEmbedding K hK hm (ANNS.SmoothFunctions.realDeriv K f) φ
  rw [smoothEmbedding_eq_regular, smoothEmbedding_eq_regular]
  exact congrArg (fun u : Space ↦ u φ)
    (derivative_regular ((ANNS.SmoothFunctions.contDiff_real K f).of_le (by simp)))

/-- The specific exhaustion used in ANNS I.6.50. -/
def standardCover : ANNS.SmoothFunctions.CompactCover (univ : Set ℝ) where
  sets n := Icc (-(n : ℝ) - 1) ((n : ℝ) + 1)
  compact _ := isCompact_Icc
  subset _ := subset_univ _
  covers x _ := by
    obtain ⟨n, hn⟩ := exists_nat_gt |x|
    exact ⟨n, by constructor <;> linarith [le_abs_self x, neg_abs_le x]⟩

theorem standardCover_nested (n : ℕ) :
    standardCover.sets n ⊆ interior (standardCover.sets (n + 1)) := by
  rw [show standardCover.sets (n + 1) = Icc (-(n + 1 : ℕ) - (1 : ℝ)) ((n + 1 : ℕ) + (1 : ℝ)) from rfl,
    interior_Icc]
  intro x hx
  change -(n : ℝ) - 1 ≤ x ∧ x ≤ (n : ℝ) + 1 at hx
  simp only [mem_Ioo, Nat.cast_add, Nat.cast_one]
  constructor <;> linarith [hx.1, hx.2]

theorem standardCover_coversLocally : standardCover.CoversLocally :=
  standardCover.coversLocally_of_nested standardCover_nested

theorem standardCover_monotone : Monotone standardCover.sets :=
  standardCover.monotone_of_nested standardCover_nested

/-- A concrete reusable version of the smooth-to-distribution inclusion in I.6.50. -/
def standardEmbedding := smoothEmbedding standardCover standardCover_coversLocally standardCover_monotone

end ANNS.Distribution.RealLine
