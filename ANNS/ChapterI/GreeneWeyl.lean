module

public import ANNS.ChapterI.GreeneContinuousDensity
public import ANNS.ChapterI.EllipticDistributionClassical

/-! # A continuous weak solution of a scalar elliptic equation is a classical solution
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.GreeneWu
open Module

open EllipticLocal CoordinatePDE

variable {n m : ℕ} {U K : Set (Chart n)} {A : Coefficients n 1 m}

theorem continuous_density_eq {u v : Chart n → ℂ} (ho : IsOpen U)
    (hu : ContinuousOn u U) (hv : ContinuousOn v U)
    (h : ∀ f : Chart n → ℂ,ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ U →
      densityPair u f = densityPair v f) : EqOn u v U := by
  have he := ae_iff.mp (continuous_density_ae ho hu hv h)
  intro x hx
  by_contra hn
  have hm : {y | ¬(y ∈ U → u y = v y)} ∈ 𝓝 x := by
    filter_upwards [ho.mem_nhds hx,
      ((hu.sub hv).continuousAt (ho.mem_nhds hx)).eventually_ne
        (show (u-v) x ≠ 0 from sub_ne_zero.mpr hn)] with y hy hy'
    exact fun hh ↦ hy' (sub_eq_zero.mpr (hh hy))
  obtain ⟨V,hV,ho',hx'⟩ := mem_nhds_iff.mp hm
  exact (ho'.measure_pos volume ⟨x,hx'⟩).ne' (measure_mono_null hV he)

def Weak (U : Set (Chart n)) (A : Coefficients n 1 m) (u : Chart n → ℂ) : Prop :=
  ∀ K ⊆ U,IsCompact K → ∀ ψ : Fin 1 → Chart n → ℂ,(∀ b,ContDiff ℝ ∞ (ψ b)) →
    (∀ b,tsupport (ψ b) ⊆ K) → densityPair u (transposeSystem A ψ 0) = 0

theorem weak_classical (ho : IsOpen U) (ha : SmoothCoefficients U A)
    (he : ∀ x ∈ U,EllipticAt A x) {u : Chart n → ℂ} (hu : ContinuousOn u U) :
    Weak U A u ↔ ContDiffOn ℝ ∞ u U ∧
      ∀ b,EqOn (runSystem A (fun _ ↦ u) b) 0 U := by
  obtain ⟨T,hT⟩ := continuous_representative ho hu
  let g : Fin 1 → Chart n → ℂ := fun _ ↦ 0
  have hg : ∀ a,ContDiffOn ℝ ∞ (g a) U := fun _ ↦ contDiffOn_const
  have iff' : Weak U A u ↔ DistributionEquation U A T g := by
    have hv (L) (hl : L ⊆ U) (hL : IsCompact L) (ψ : Fin 1 → Chart n → ℂ)
        (hf : ∀ b,ContDiff ℝ ∞ (ψ b)) (hs : ∀ b,tsupport (ψ b) ⊆ L) :
        distributionValue (T 0) (transposeSystem A ψ 0) = densityPair u (transposeSystem A ψ 0) :=
      hT 0 _ (smooth_transpose_test ho ha hl hL hf hs 0)
        (hL.of_isClosed_subset (isClosed_tsupport _) (transpose_support A hL.isClosed hs 0))
        ((transpose_support A hL.isClosed hs 0).trans hl)
    constructor
    · intro h L hl hL ψ hf hs
      rw [Fin.sum_univ_one,hv L hl hL ψ hf hs,h L hl hL ψ hf hs]
      simp [g,densityPair]
    · intro h L hl hL ψ hf hs
      rw [← hv L hl hL ψ hf hs,← Fin.sum_univ_one (fun a ↦ distributionValue (T a)
        (transposeSystem A ψ a)),h L hl hL ψ hf hs]
      simp [g,densityPair]
  rw [iff']
  constructor
  · intro h
    obtain ⟨v,hv,hr⟩ := distribution_chart ho (Ω := ⟨U,ho⟩) Subset.rfl he ha hg h
    have hu' := (hv 0).congr (continuous_density_eq ho hu (hv 0).continuousOn
      (fun f hf hc hs ↦ (hT 0 f hf hc hs).symm.trans (hr 0 f hf hc hs)))
    exact ⟨hu',(classical_distribution_iff ho ha (fun _ ↦ hu') hT hg).mp h⟩
  · rintro ⟨hu',h⟩
    exact (classical_distribution_iff ho ha (fun _ ↦ hu') hT hg).mpr h

end ANNS.GreeneWu
