module

public import ANNS.ChapterI.EllipticWeakTranslations

/-! # Removing coefficient differences from the adjoint tests

Every error is a lower difference of a locally null sequence times a bounded derivative test.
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


theorem adjointTerms_smooth (hA : ∀ z a b,ContDiff ℝ ∞ (fun y ↦ A z y a b))
    (hF : ∀ a t,ContDiff ℝ ∞ (F a t)) (a : Fin r) (z : FullIndex n r m) (t : ℕ) :
    ContDiff ℝ ∞ (adjointTerms A F a z t) :=
  (Complex.conjCLE.contDiff.comp (hA _ _ _)).mul (hF _ _)

theorem weakSum_null (h : ∀ a z, LocallyNull U (H a z)) (ht : InteriorTests U m ψ) :
    Tendsto (weakSum H ψ) atTop (𝓝 0) := by
  obtain ⟨hb,K,hk,hK,hs⟩ := ht
  have he (a : Fin r) (z : FullIndex n r m) : Tendsto
      (fun t ↦ testPair (H a z t) (diff (canonicalWord z.1.2) (ψ z.2 t))) atTop (𝓝 0) := by
    have hf := (hb z.2).jet (canonicalWord z.1.2) (l := 0)
      (by rw [zero_add,canonicalWord_length]; exact Nat.le_of_lt_succ z.1.1.isLt)
    apply (h a z K hk hK).pair (hf.value K)
    filter_upwards [hs] with t ht x hx
    exact Or.inr (image_eq_zero_of_notMem_tsupport fun h ↦ hx (ht z.2 (diff_support _ _ h)))
  unfold weakSum
  simpa only [Finset.sum_const_zero] using
    tendsto_finsetSum Finset.univ (fun a _ ↦ tendsto_finsetSum Finset.univ (fun z _ ↦ he a z))

theorem weakSum_sub {J : Fin r → FullIndex n r m → ℕ → Chart n → ℂ}
    (h : ∀ a z t, ContDiff ℝ ∞ (H a z t)) (hj : ∀ a z t,ContDiff ℝ ∞ (J a z t))
    (ht : InteriorTests U m ψ) :
    ∀ᶠ t in atTop,weakSum H ψ t - weakSum J ψ t =
      weakSum (fun a z t y ↦ H a z t y - J a z t y) ψ t := by
  obtain ⟨hb,K,_,hK,hs⟩ := ht
  filter_upwards [hs] with t ht
  simp only [weakSum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro z _
  exact testPair_sub_left (h _ _ _).continuous (hj _ _ _).continuous
    (diff_smooth_global _ ((hb _).smooth _)).continuous
    (hK.of_isClosed_subset (isClosed_tsupport _) ((diff_support _ _).trans (ht _)))

theorem weak_quotient_test (hU : IsOpen U)
    (hA : ∀ z a b,ContDiff ℝ ∞ (fun y ↦ A z y a b))
    (hF : ∀ a t,ContDiff ℝ ∞ (F a t)) (hr : RapidWeak U (adjointTerms A F))
    (w : List (Fin n)) (hl : ∀ z : List (Fin n),z.length < w.length →
      ∀ a,LocallyNull U (quotients z (F a))) (ht : InteriorTests U m ψ) :
    Tendsto (weakSum (adjointTerms A (fun a ↦ quotients w (F a))) ψ) atTop (𝓝 0) := by
  let G := fun a ↦ quotients w (F a)
  let H := fun a z ↦ quotients w (adjointTerms A F a z)
  let J := adjointTerms A G
  have hH : ∀ a z t, ContDiff ℝ ∞ (H a z t) :=
    fun a z ↦ quotients_smooth (adjointTerms_smooth hA hF a z) w
  have hJ : ∀ a z t, ContDiff ℝ ∞ (J a z t) :=
    adjointTerms_smooth hA (fun a ↦ quotients_smooth (hF a) w)
  have he : Tendsto (weakSum H ψ) atTop (𝓝 0) := by
    simpa only [pow_zero,one_mul] using (hr.iterate hU (adjointTerms_smooth hA hF) w ψ ht 0)
  have hd (a z) : LocallyNull U (fun t y ↦ H a z t y - J a z t y) :=
    difference_commutator (G := F a) hU
      (regularFactor_of_smooth (Complex.conjCLE.contDiff.comp (hA z.1 a z.2))) w
      (fun v hv ↦ hl v hv a)
  have hh := he.sub (weakSum_null hd ht)
  rw [sub_zero] at hh
  refine hh.congr' ?_
  filter_upwards [weakSum_sub hH hJ ht] with t ht'
  rw [← ht',sub_sub_cancel]

end ANNS.EllipticLocal
