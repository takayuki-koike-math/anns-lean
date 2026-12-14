module

public import ANNS.ChapterI.EllipticWeakSystem
public import ANNS.ChapterI.EllipticDifferenceExtension

/-! # Locality of the weak equation and extension across the edge of a chart

The distribution is tested only in the smaller window where all extensions agree.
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


theorem weakSum_congr {J : Fin r → FullIndex n r m → ℕ → Chart n → ℂ}
    {t : ℕ} (he : ∀ a z,EqOn (H a z t) (J a z t) U)
    (hs : ∀ b,tsupport (ψ b t) ⊆ U) : weakSum H ψ t = weakSum J ψ t := by
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro z _
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ U
  · rw [he a z hy]
  · have hz : y ∉ tsupport (diff (canonicalWord z.1.2) (ψ z.2 t)) :=
      fun h ↦ hy (hs z.2 (diff_support _ _ h))
    simp [image_eq_zero_of_notMem_tsupport hz]

theorem RapidWeak.congr {V : Set (Chart n)}
    {J : Fin r → FullIndex n r m → ℕ → Chart n → ℂ}
    (h : RapidWeak U H) (hs : V ⊆ U)
    (he : ∀ a z t,EqOn (H a z t) (J a z t) V) : RapidWeak V J := by
  rintro ψ ⟨hb,L,hl,hL,hψ⟩ p
  refine (h ψ ⟨hb,L,hl.trans hs,hL,hψ⟩ p).congr' ?_
  filter_upwards [hψ] with t ht
  rw [weakSum_congr (J := J) (ψ := ψ) (fun a z ↦ he a z t) (fun b ↦ (ht b).trans hl)]

theorem weak_window (hU : IsOpen U) (hx : x ∈ U) (hm : 0 < m) (h : EllipticAt A x)
    (hA : ∀ z a b,ContDiffOn ℝ ∞ (fun y ↦ A z y a b) U) :
    ∃ W : Set (Chart n),IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧
      ∀ F : Fin r → ℕ → Chart n → ℂ, (∀ a t, ContDiffOn ℝ ∞ (F a t) U) →
        (∀ a, LocallyNull U (F a)) → RapidWeak U (adjointTerms A F) →
        ∀ c : Chart n → ℂ,ContDiff ℝ ∞ c → HasCompactSupport c → tsupport c ⊆ W →
          ∀ a w,Vanishes univ (quotients w (fun t y ↦ c y * F a t y)) := by
  obtain ⟨V,hV,hxV,hv,T,he,ht⟩ := smooth_window_extension hU (singleton_subset_iff.mpr hx)
    isCompact_singleton
  have hx' : x ∈ V := hxV (mem_singleton x)
  let B : Coefficients n r m := fun z y ↦ Matrix.of fun a b ↦ T (fun t ↦ A z t a b) y
  have hB : ∀ z a b,ContDiff ℝ ∞ (fun y ↦ B z y a b) :=
    fun z a b ↦ ht _ (hA z a b)
  have he' (z) (y : Chart n) (hy : y ∈ V) : A z y = B z y := by
    ext a b
    exact he (fun t ↦ A z t a b) hy
  have hh : EllipticAt B x := by
    intro ξ hξ
    have hs : symbol B x (realCovector ξ) = symbol A x (realCovector ξ) := by
      unfold symbol symbolMatrix
      simp only [he' _ x hx']
    rw [hs]
    exact h ξ hξ
  obtain ⟨Z,hZ,hxZ,hz⟩ := dual_neighborhood hm hh
    (fun a z ↦ (hB ⟨Fin.last m,z.1⟩ a z.2).continuous)
  refine ⟨Z ∩ V,hZ.inter hV,⟨hxZ,hx'⟩,inter_subset_right.trans hv,?_⟩
  intro F hF hf hr c hc hcs hcw a w
  let G := fun a t ↦ T (F a t)
  have hg (b : Fin r) : LocallyNull (Z ∩ V) (G b) := by
    intro K hk hK
    exact (hf b K (hk.trans (inter_subset_right.trans hv)) hK).congr fun t ↦
      (he _).mono (hk.trans inter_subset_right)
  have hrr : RapidWeak (Z ∩ V) (adjointTerms B G) := by
    refine hr.congr (inter_subset_right.trans hv) ?_
    intro a z t y hy
    unfold adjointTerms
    rw [he' _ _ hy.2,he (F a t) hy.2]
  have hq := weak_all_differences (hZ.inter hV) hB
    (fun K hk ↦ hz K (hk.trans inter_subset_left)) (fun a t ↦ ht _ (hF a t)) hg hrr
  have hcut : (fun t y ↦ c y * F a t y) = fun t y ↦ c y * G a t y := by
    funext t y
    by_cases hy : y ∈ tsupport c
    · exact congrArg (c y * ·) (he _ (hcw hy).2)
    · rw [image_eq_zero_of_notMem_tsupport hy,zero_mul,zero_mul]
  rw [hcut]
  exact localized_quotients (hZ.inter hV) hc hcw hcs (fun z ↦ hq z a) w

end ANNS.EllipticLocal
