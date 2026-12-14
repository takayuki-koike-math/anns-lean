module

public import ANNS.ChapterI.EllipticForcedSource

/-! # Local estimates for variable-coefficient adjoint equations with a nonzero source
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

theorem forced_quotient_test (hU : IsOpen U)
    (hA : ∀ z a b,ContDiff ℝ ∞ (fun y ↦ A z y a b))
    (hF : ∀ a t,ContDiff ℝ ∞ (F a t)) (hr : WeakDifferenceBound U (adjointTerms A F))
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
  have he : Tendsto (weakSum H ψ) atTop (𝓝 0) := hr w ψ ht
  have hd (a z) : LocallyNull U (fun t y ↦ H a z t y - J a z t y) :=
    difference_commutator (G := F a) hU
      (regularFactor_of_smooth (Complex.conjCLE.contDiff.comp (hA z.1 a z.2))) w
      (fun v hv ↦ hl v hv a)
  have hh := he.sub (weakSum_null hd ht)
  rw [sub_zero] at hh
  refine hh.congr' ?_
  filter_upwards [weakSum_sub hH hJ ht] with t ht'
  rw [← ht',sub_sub_cancel]

theorem forced_all_differences (hU : IsOpen U)
    (hA : ∀ z a b,ContDiff ℝ ∞ (fun y ↦ A z y a b))
    (hd : ∀ K ⊆ U, DualControlled A K)
    (hF : ∀ a t,ContDiff ℝ ∞ (F a t)) (hf : ∀ a,LocallyNull U (F a))
    (hr : WeakDifferenceBound U (adjointTerms A F)) (w : List (Fin n)) (a : Fin r) :
    LocallyNull U (quotients w (F a)) := by
  suffices H : ∀ k,∀ v : List (Fin n),v.length ≤ k →
      ∀ d,LocallyNull U (quotients v (F d)) from H _ w le_rfl a
  intro k
  induction k with
  | zero =>
    intro v hv
    rw [show v = [] from List.length_eq_zero_iff.mp (by omega)]
    exact hf
  | succ k ih =>
    intro v hv
    cases v with
    | nil => exact hf
    | cons i v =>
      rw [List.length_cons] at hv
      apply weak_recovery hU i hA hd (fun d ↦ quotients_smooth (hF d) v) (ih v (by omega))
      exact fun _ ht ↦ forced_quotient_test hU hA hF hr (i::v)
        (fun z hz ↦ ih z (by rw [List.length_cons] at hz; omega)) ht

end ANNS.EllipticLocal
