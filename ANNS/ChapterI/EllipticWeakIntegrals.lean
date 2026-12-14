module

public import ANNS.ChapterI.EllipticWeakWeights

/-! # Weak adjoint sums are ordinary integrals against the operator on compact tests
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

variable {U K : Set (Chart n)}
    {H : Fin r → FullIndex n r m → ℕ → Chart n → ℂ}
    {ψ F : Fin r → ℕ → Chart n → ℂ}


theorem weakSum_integral (hU : IsOpen U) (hk : K ⊆ U) (hK : IsCompact K)
    (hA : ∀ z a b,ContDiffOn ℝ ∞ (fun y ↦ A z y a b) U) {t : ℕ}
    (hF : ∀ a,ContDiffOn ℝ ∞ (F a t) U)
    (hψ : ∀ b,ContDiff ℝ ∞ (ψ b t)) (hs : ∀ b,tsupport (ψ b t) ⊆ K) :
    weakSum (adjointTerms A F) ψ t =
      ∑ a,testPair (F a t) (operatorFamily A ψ a t) := by
  apply Finset.sum_congr rfl
  intro a _
  let φ := fun (z : FullIndex n r m) y ↦
    conj (F a t y) * (A z.1 y a z.2 * diff (canonicalWord z.1.2) (ψ z.2 t) y)
  have hi (z : FullIndex n r m) : Integrable (φ z) volume := by
    let c := diff (canonicalWord z.1.2) (ψ z.2 t)
    have hc : tsupport c ⊆ K := (diff_support _ _).trans (hs _)
    have hf : ContDiffOn ℝ ∞ (fun y ↦ conj (F a t y) * A z.1 y a z.2) U :=
      (Complex.conjCLE.contDiff.comp_contDiffOn (hF a)).mul (hA _ _ _)
    obtain ⟨h₁,h₂⟩ := compact_multiplier hU (diff_smooth_global _ (hψ z.2))
      (hK.of_isClosed_subset (isClosed_tsupport _) hc) (hc.trans hk) hf
    refine (h₁.continuous.integrable_of_hasCompactSupport h₂).congr ?_
    filter_upwards with y
    unfold φ
    ring
  calc
    _ = ∑ z, ∫ y,φ z y := by
      apply Finset.sum_congr rfl
      intro z _
      exact (testPair_mul (F a t) (fun y ↦ A z.1 y a z.2)
        (diff (canonicalWord z.1.2) (ψ z.2 t))).symm
    _ = _ := by
      rw [← integral_finsetSum _ (fun z _ ↦ hi z)]
      apply integral_congr_ae
      filter_upwards with y
      simp only [φ,operatorFamily,applyOperator,Fintype.sum_prod_type,Finset.mul_sum]
      rfl

theorem operatorFamily_support (A : Coefficients n r m) {t : ℕ}
    (hs : ∀ b,tsupport (ψ b t) ⊆ K) (a : Fin r) (y : Chart n) (hy : y ∉ K) :
    operatorFamily A ψ a t y = 0 := by
  apply Finset.sum_eq_zero
  intro z _
  apply Finset.sum_eq_zero
  intro b _
  have hz : y ∉ tsupport (diff (canonicalWord z.2) (ψ b t)) :=
    fun h ↦ hy (hs b (diff_support _ _ h))
  exact mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport hz)

theorem operatorFamily_bound (hA : ∀ z a b,ContDiffOn ℝ ∞ (fun y ↦ A z y a b) U)
    (hψ : ∀ b,TestFamily m (ψ b)) (a : Fin r) {σ : ℕ → ℂ}
    (hσ : Tendsto σ atTop (𝓝 0)) :
    LocallyNull U (scaled σ (operatorFamily A ψ a)) := by
  intro L hl hL
  have hv (z : JetIndex n m) (b : Fin r) :=
    (((hψ b).jet (canonicalWord z.2) (l := 0) (by rw [zero_add,canonicalWord_length]; exact Nat.le_of_lt_succ z.1.isLt)).value L σ hσ).mul
      hL ((hA z a b).continuousOn.mono hl)
  apply (Vanishes.sum Finset.univ (fun z ↦ Vanishes.sum Finset.univ (hv z))).congr
  intro t y _
  simp only [scaled,operatorFamily,applyOperator,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  exact Finset.sum_congr rfl fun b _ ↦ mul_left_comm _ _ _

end ANNS.EllipticLocal
