module

public import ANNS.ChapterI.EllipticTranslatedTests

/-! # Differencing a weak system with a rapidly vanishing residual

The coefficient is kept inside the distribution until all differences have been transferred back from the test.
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

def weakSum (H : Fin r → FullIndex n r m → ℕ → Chart n → ℂ)
    (ψ : Fin r → ℕ → Chart n → ℂ) (t : ℕ) : ℂ :=
  ∑ a,∑ z,testPair (H a z t) (diff (canonicalWord z.1.2) (ψ z.2 t))

def adjointTerms (A : Coefficients n r m) (F : Fin r → ℕ → Chart n → ℂ)
    (a : Fin r) (z : FullIndex n r m) (t : ℕ) (y : Chart n) : ℂ :=
  conj (A z.1 y a z.2) * F a t y

def InteriorTests (U : Set (Chart n)) (m : ℕ) (ψ : Fin r → ℕ → Chart n → ℂ) : Prop :=
  (∀ b,TestFamily m (ψ b)) ∧
    ∃ K ⊆ U,IsCompact K ∧ ∀ᶠ t in atTop,∀ b,tsupport (ψ b t) ⊆ K

def RapidWeak (U : Set (Chart n)) (H : Fin r → FullIndex n r m → ℕ → Chart n → ℂ) : Prop :=
  ∀ ψ,InteriorTests U m ψ → ∀ p : ℕ,
    Tendsto (fun t ↦ (stepSize t : ℂ)⁻¹ ^ p * weakSum H ψ t) atTop (𝓝 0)

theorem InteriorTests.backwards (ht : InteriorTests U m ψ) (hU : IsOpen U) (i : Fin n) :
    InteriorTests U m (fun b ↦ EllipticLocal.backwards i (ψ b)) := by
  obtain ⟨h,k,hs,hk,hc⟩ := ht
  obtain ⟨L,hl,hL,he⟩ := shifted_support hU hs hk i
  refine ⟨fun b ↦ (h b).backwards i,L,hl,hL,?_⟩
  filter_upwards [he,hc] with t h₁ h₂ b
  exact h₁ _ (h₂ b)

theorem weakSum_delta (h : ∀ a z t, Continuous (H a z t))
    (i : Fin n) (ht : InteriorTests U m ψ) :
    ∀ᶠ t in atTop,weakSum (fun a z ↦ delta i (H a z)) ψ t =
      (stepSize t : ℂ)⁻¹ * (weakSum H (fun b ↦ backwards i (ψ b)) t - weakSum H ψ t) := by
  obtain ⟨hb,K,_,hk,hs⟩ := ht
  filter_upwards [hs] with t ht
  unfold weakSum
  simp only [← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro z _
  let w := canonicalWord z.1.2
  have hh : HasCompactSupport (diff w (ψ z.2 t)) :=
    hk.of_isClosed_subset (isClosed_tsupport _) ((diff_support w _).trans (ht z.2))
  have he := testPair_delta (F := H a z) (G := fun s ↦ diff w (ψ z.2 s)) i t (h a z t)
    (diff_smooth_global _ ((hb z.2).smooth t)).continuous hh
  rw [testPair_moves i (H a z) (fun s ↦ diff w (ψ z.2 s)) t] at he
  rw [diff_backwards]
  exact he

theorem RapidWeak.step (h : RapidWeak U H) (hU : IsOpen U)
    (hs : ∀ a z t, Continuous (H a z t)) (i : Fin n) :
    RapidWeak U (fun a z ↦ delta i (H a z)) := by
  intro ψ ht p
  have hh := (h _ (ht.backwards hU i) (p+1)).sub (h ψ ht (p+1))
  rw [sub_zero] at hh
  refine hh.congr' ?_
  filter_upwards [weakSum_delta hs i ht] with t he
  rw [he,pow_succ]
  ring

theorem RapidWeak.iterate (h : RapidWeak U H) (hU : IsOpen U)
    (hs : ∀ a z t, ContDiff ℝ ∞ (H a z t)) (w : List (Fin n)) :
    RapidWeak U (fun a z ↦ quotients w (H a z)) := by
  induction w with
  | nil => exact h
  | cons i w ih =>
    exact ih.step hU (fun a z t ↦ (quotients_smooth (hs a z) w t).continuous) i

end ANNS.EllipticLocal
