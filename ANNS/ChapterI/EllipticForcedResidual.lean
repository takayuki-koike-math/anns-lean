module

public import ANNS.ChapterI.EllipticForcedRecovery
public import ANNS.ChapterI.EllipticBesselSystem
public import ANNS.ChapterI.EllipticRapidApproximation

/-! # Local weak equations for actual L² data and rapidly convergent smooth approximations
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


def SolvesByDuality (U : Set (Chart n)) (A : Coefficients n r m)
    (T : Fin r → (Chart n → ℂ) → ℂ) (g : Fin r → Chart n → ℂ) : Prop :=
  ∀ K ⊆ U, IsCompact K → ∀ ψ : Fin r → Chart n → ℂ,(∀ b,ContDiff ℝ ∞ (ψ b)) →
    (∀ b,tsupport (ψ b) ⊆ K) → ∑ a,T a (runSystem A ψ a) = ∑ b,testPair (g b) (ψ b)

theorem run_support (A : Coefficients n r m) {φ : Fin r → Chart n → ℂ} (hK : IsClosed K)
    (hφ : ∀ b,tsupport (φ b) ⊆ K) (a : Fin r) : tsupport (runSystem A φ a) ⊆ K := by
  apply closure_minimal _ hK
  intro y hy
  by_contra hn
  exact hy (operatorFamily_support A (ψ := fun b _ ↦ φ b) (t := 0) hφ a y hn)

theorem rapid_L2_residual (hU : IsOpen U)
    (hA : ∀ z a b,ContDiff ℝ ∞ (fun y ↦ A z y a b))
    {u : Fin r → L2Chart n} {g : Fin r → Chart n → ℂ}
    (he : SolvesByDuality U A (fun a ↦ testPair (u a)) g)
    {v : Fin r → ℕ → L2Chart n} (hv : ∀ a t,v a t =ᵐ[volume] F a t)
    (hF : ∀ a t,ContDiff ℝ ∞ (F a t))
    (hr : ∀ a,∀ p : ℕ,Tendsto (fun t ↦ ((stepSize t : ℂ)⁻¹ ^ p) •
      (v a t - u a)) atTop (𝓝 0)) :
    ForcedWeak U (adjointTerms A F) (fun a _ ↦ g a) := by
  rintro ψ ⟨hb,L,hL,hl,hs⟩ p
  let w := fun a t ↦ ((stepSize t : ℂ)⁻¹ ^ p) • (v a t - u a)
  let η := operatorFamily A ψ
  have ha (a : Fin r) : Tendsto (fun t ↦ testPair (w a t) (η a t)) atTop (𝓝 0) := by
    have hw : Vanishes L (fun t ↦ (w a t : Chart n → ℂ)) :=
      Vanishes.of_ae _ (by simpa only [norm_zero,w] using (hr a p).norm) (fun _ ↦ EventuallyEq.rfl)
    refine hw.pair (fun σ hσ ↦ operatorFamily_bound (fun z a b ↦ (hA z a b).contDiffOn)
      hb a hσ L hL hl) ?_
    filter_upwards [hs] with t ht x hx
    exact Or.inr (operatorFamily_support A ht a x hx)
  have ht := tendsto_finsetSum Finset.univ fun a _ ↦ ha a
  simp only [Finset.sum_const_zero] at ht
  refine ht.congr' ?_
  filter_upwards [hs] with t hψ
  have hsm (b) := (hb b).smooth t
  rw [weakSum_integral hU hL hl (fun z a b ↦ (hA z a b).contDiffOn)
    (fun a ↦ (hF a t).contDiffOn) hsm hψ]
  have heq : sourcePair (fun a _ ↦ g a) ψ t = ∑ a,testPair (u a) (η a t) :=
    (he L hL hl (fun b ↦ ψ b t) hsm hψ).symm
  rw [heq,← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  have hk : HasCompactSupport (η a t) :=
    hl.of_isClosed_subset (isClosed_tsupport _)
      (run_support A (φ := fun b ↦ ψ b t) hl.isClosed hψ a)
  let f : Cut n := ⟨ofContDiff _ _ (η a t)
    (operatorFamily_smooth hA (fun b ↦ (hb b).smooth) a t),hk⟩
  have hf : jet (zeroIndex n) f =ᵐ[volume] η a t := jet_value f
  change testPair (w a t) (η a t) = _ * (testPair (F a t) (η a t) - _)
  rw [testPair_eq_inner (v := w a t) EventuallyEq.rfl hf,testPair_eq_inner (hv a t) hf,
    testPair_eq_inner (v := u a) EventuallyEq.rfl hf]
  simp only [w,inner_smul_left,inner_sub_left,map_pow,map_inv₀,Complex.conj_ofReal]

end ANNS.EllipticLocal
