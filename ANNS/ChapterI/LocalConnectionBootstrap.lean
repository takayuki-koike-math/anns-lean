module

public import ANNS.ChapterI.LocalCutoffAlgebra
public import ANNS.ChapterI.LocalCovariantDbar
public import ANNS.ChapterI.LocalSobolevSmooth

/-! # Smooth regularity for finite systems dbar_j f + Gamma_j f = h_j

The coefficient matrices are smooth only on the open domain and may be
unbounded there. Every compact cutoff gains all Sobolev orders. In particular
the actual locally L2 weak solution has smooth representatives of all its
components. This is a variable lower-order system, not an arbitrary principal
symbol ellipticity theorem.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
open Set Function MeasureTheory TemperedDistribution
open scoped SchwartzMap ContDiff

namespace ANNS.LocalCovariantDbar
open WeakWirtinger LocalWeakWirtinger LocalFourierCutoff

theorem localize_coefficient_sobolev {n r : ℕ} {Ω : Set (Space n)} (hΩ : IsOpen Ω)
    (Γ : Space n → Matrix (Fin r) (Fin r) ℂ) (f : Fin r → Space n → ℂ)
    (hΓ : ∀ a b,ContDiffOn ℝ ∞ (fun x ↦ Γ x a b) Ω)
    (hf : ∀ a,LocalLp.On (f a) 2 volume Ω) {s : ℝ}
    (hreg : ∀ (b : Fin r) (a : 𝓢(Space n,ℂ))
      (hc : HasCompactSupport (a : Space n → ℂ)) (hs : tsupport (a : Space n → ℂ) ⊆ Ω),
      MemSobolev s 2 (localize (hf b) a hc hs : 𝓢'(Space n,ℂ)))
    (b : Fin r) (a : 𝓢(Space n,ℂ)) (hc : HasCompactSupport (a : Space n → ℂ))
    (hs : tsupport (a : Space n → ℂ) ⊆ Ω) :
    MemSobolev s 2 (localize
      (coefficient_localLp hΩ Γ f (fun i k ↦ (hΓ i k).continuousOn) hf b) a hc hs : 𝓢'(Space n,ℂ)) := by
  let ht (k : Fin r) : LocalLp.On (fun x ↦ Γ x b k*f k x) 2 volume Ω :=
    (hf k).mul_continuousOn hΩ (hΓ b k).continuousOn
  have he : localize (coefficient_localLp hΩ Γ f (fun i k ↦ (hΓ i k).continuousOn) hf b) a hc hs=
      ∑ k,localize (ht k) a hc hs := by
    apply Lp.ext
    filter_upwards [localize_coe
      (coefficient_localLp hΩ Γ f (fun i k ↦ (hΓ i k).continuousOn) hf b) a hc hs,
      Lp.coeFn_fun_finsetSum Finset.univ (fun k ↦ localize (ht k) a hc hs),
      ae_all_iff.mpr (fun k ↦ localize_coe (ht k) a hc hs)] with x hx hsum hterm
    rw [hx,hsum]
    simp only [coefficientTerm,Finset.smul_sum]
    exact Finset.sum_congr rfl (fun k _ ↦ (hterm k).symm)
  rw [he]
  change MemSobolev s 2 (Lp.toTemperedDistributionCLM ℂ volume 2 (∑ k,localize (ht k) a hc hs))
  rw [map_sum]
  apply WirtingerSobolev.sobolev_sum
  intro k _
  rw [localize_smooth_mul hΩ (hf k) (hΓ b k) (ht k) a hc hs]
  exact hreg k _ _ _

theorem localize_sobolev {n r : ℕ} {Ω : Set (Space n)} (hΩ : IsOpen Ω)
    (Γ : Fin n → Space n → Matrix (Fin r) (Fin r) ℂ)
    (f : Fin r → Space n → ℂ) (h : Fin n → Fin r → Space n → ℂ)
    (hΓ : ∀ j a b,ContDiffOn ℝ ∞ (fun x ↦ Γ j x a b) Ω)
    (hf : ∀ a,LocalLp.On (f a) 2 volume Ω)
    (hh : ∀ j a,ContDiffOn ℝ ∞ (h j a) Ω)
    (hw : ∀ j,HasDerivativeOn Ω (Γ j) f (h j) j) (m : ℕ) :
    ∀ (b : Fin r) (a : 𝓢(Space n,ℂ)) (hc : HasCompactSupport (a : Space n → ℂ))
      (hs : tsupport (a : Space n → ℂ) ⊆ Ω),
      MemSobolev (m : ℝ) 2 (localize (hf b) a hc hs : 𝓢'(Space n,ℂ)) := by
  have hhL (j : Fin n) (b : Fin r) : LocalLp.On (h j b) 2 volume Ω :=
    LocalLp.continuousOn volume 2 hΩ (hh j b).continuousOn
  induction m with
  | zero =>
    intro b a hc hs
    simpa only [Nat.cast_zero] using memSobolev_zero_iff.mpr ⟨localize (hf b) a hc hs,rfl⟩
  | succ m ih =>
    intro b a hc hs
    have hd (j : Fin n) : MemSobolev (m : ℝ) 2
        (WirtingerSobolev.dbar j (localize (hf b) a hc hs : 𝓢'(Space n,ℂ))) := by
      let hcf := coefficient_localLp hΩ (Γ j) f (fun i k ↦ (hΓ j i k).continuousOn) hf b
      let hq := corrected_localLp hΩ (Γ j) f (h j) (fun i k ↦ (hΓ j i k).continuousOn)
        hf (hhL j) b
      rw [localize_dbar_of_localLp (hf b) hq j (hw j b) a hc hs]
      apply (ih b _ _ _).add
      rw [localize_sub (hhL j b) hcf hq a hc hs]
      change MemSobolev (m : ℝ) 2 (Lp.toTemperedDistributionCLM ℂ volume 2
        (localize (hhL j b) a hc hs-localize hcf a hc hs))
      rw [map_sub]
      apply MemSobolev.sub
      · rw [Lp.toTemperedDistributionCLM_apply,localize_smooth_distribution hΩ (hhL j b) (hh j b) a hc hs]
        exact SchwartzMap.memSobolev _
      · exact localize_coefficient_sobolev hΩ (Γ j) f (hΓ j) hf ih b a hc hs
    simpa only [Nat.cast_add,Nat.cast_one] using WirtingerSobolev.dbar_reverse (ih b a hc hs) hd

theorem smooth_representatives {n r : ℕ} {Ω : Set (Space n)} (hΩ : IsOpen Ω)
    (Γ : Fin n → Space n → Matrix (Fin r) (Fin r) ℂ)
    (f : Fin r → Space n → ℂ) (h : Fin n → Fin r → Space n → ℂ)
    (hΓ : ∀ j a b,ContDiffOn ℝ ∞ (fun x ↦ Γ j x a b) Ω)
    (hf : ∀ a,LocalLp.On (f a) 2 volume Ω)
    (hh : ∀ j a,ContDiffOn ℝ ∞ (h j a) Ω)
    (hw : ∀ j,HasDerivativeOn Ω (Γ j) f (h j) j) :
    ∃ v : Fin r → Space n → ℂ,∀ b,ContDiffOn ℝ ∞ (v b) Ω ∧ v b=ᵐ[volume.restrict Ω] f b := by
  have he (b : Fin r) := smooth_of_all_localizations hΩ (hf b)
    (fun a hc hs m ↦ localize_sobolev hΩ Γ f h hΓ hf hh hw m b a hc hs)
  choose v hv using he
  exact ⟨v,hv⟩

end ANNS.LocalCovariantDbar
