module

public import ANNS.ChapterI.EllipticWeakWeights
public import ANNS.ChapterI.EllipticWeakWindows

/-! # Moving iterated differences onto the smooth right hand side of a weak equation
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
    {ψ F G : Fin r → ℕ → Chart n → ℂ}
    {σ : ℕ → ℂ}


def sourcePair (G ψ : Fin r → ℕ → Chart n → ℂ) (t : ℕ) : ℂ :=
  ∑ a,testPair (G a t) (ψ a t)

def ForcedWeak (U : Set (Chart n)) (H : Fin r → FullIndex n r m → ℕ → Chart n → ℂ)
    (G : Fin r → ℕ → Chart n → ℂ) : Prop :=
  ∀ ψ,InteriorTests U m ψ → ∀ p : ℕ, Tendsto (fun t ↦ (stepSize t : ℂ)⁻¹ ^ p *
    (weakSum H ψ t - sourcePair G ψ t)) atTop (𝓝 0)

theorem sourcePair_delta (h : ∀ a t,Continuous (G a t)) (i : Fin n) (ht : InteriorTests U m ψ) :
    ∀ᶠ t in atTop, sourcePair (fun a ↦ delta i (G a)) ψ t =
      (stepSize t : ℂ)⁻¹ * (sourcePair G (fun a ↦ backwards i (ψ a)) t - sourcePair G ψ t) := by
  obtain ⟨hb,K,_,hk,hs⟩ := ht
  filter_upwards [hs] with t ht
  simp only [sourcePair,← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  have he := testPair_delta (F := G a) (G := ψ a) i t (h _ _) ((hb _).smooth _).continuous
    (hk.of_isClosed_subset (isClosed_tsupport _) (ht _))
  rw [testPair_moves] at he
  exact he

theorem ForcedWeak.step (h : ForcedWeak U H G) (hU : IsOpen U)
    (hs : ∀ a z t,Continuous (H a z t)) (hg : ∀ a t,Continuous (G a t)) (i : Fin n) :
    ForcedWeak U (fun a z ↦ delta i (H a z)) (fun a ↦ delta i (G a)) := by
  intro ψ ht p
  have hh := (h _ (ht.backwards hU i) (p+1)).sub (h ψ ht (p+1))
  rw [sub_zero] at hh
  refine hh.congr' ?_
  filter_upwards [weakSum_delta hs i ht,sourcePair_delta hg i ht] with t he hd
  rw [he,hd,pow_succ]
  ring

theorem ForcedWeak.iterate (h : ForcedWeak U H G) (hU : IsOpen U)
    (hs : ∀ a z t,ContDiff ℝ ∞ (H a z t)) (hg : ∀ a t,ContDiff ℝ ∞ (G a t))
    (w : List (Fin n)) :
    ForcedWeak U (fun a z ↦ quotients w (H a z)) (fun a ↦ quotients w (G a)) := by
  induction w with
  | nil => exact h
  | cons i w ih =>
    exact ih.step hU (fun a z t ↦ (quotients_smooth (hs a z) w t).continuous)
      (fun a t ↦ (quotients_smooth (hg a) w t).continuous) i

theorem ForcedWeak.scale (h : ForcedWeak U (adjointTerms A F) G) (hs : Tendsto σ atTop (𝓝 0)) :
    ForcedWeak U (adjointTerms A (fun a ↦ scaled σ (F a))) (fun a ↦ scaled σ (G a)) := by
  intro ψ ht p
  have hh := hs.star.mul (h ψ ht p)
  rw [star_zero,zero_mul] at hh
  apply hh.congr'
  filter_upwards with t
  change conj (σ t) * _ = _
  rw [mul_left_comm,mul_sub]
  simp only [weakSum,sourcePair,Finset.mul_sum]
  congr 2
  · apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro z _
    have he : adjointTerms A (fun a ↦ scaled σ (F a)) a z t =
        fun y ↦ σ t * adjointTerms A F a z t y := by
      funext y
      exact mul_left_comm _ _ _
    rw [he,testPair_scalar]
  · exact Finset.sum_congr rfl fun a _ ↦ (testPair_scalar _ _ _).symm

end ANNS.EllipticLocal
