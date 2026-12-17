module

public import Oka.NullGeneric
public import Oka.NullRealize

/-! Every prime in a convergent local ring is the kernel of simultaneous evaluation along a family of actual points converging to the origin. -/

@[expose] public section
noncomputable section
namespace Oka.Nullstellensatz
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
open scoped Topology Classical ContDiff
open Set Filter Metric Polynomial HolGerm
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

variable [FiniteDimensional ℂ V]

theorem step (ind : All V) : All (V × ℂ) := by
  intro I hI
  by_cases h : I = ⊥
  · rw [h]
    exact zero_prime
  obtain ⟨a,ha,hn⟩ := exists_nonzero h
  obtain ⟨L,hL⟩ := regular_direction_of_nonzero_germ a hn
  let f := fun z => a.representative (L z)
  have hf : AnalyticAt ℂ f 0 := a.representative_analytic.comp_of_eq (L.analyticAt 0) (map_zero L)
  obtain ⟨P,u,hP,hc,⟨v,hv⟩,he⟩ := prepared_polynomial_factor f hf hL
  let e := linearEquiv L
  have he' : e a = ofFun f hf := by
    apply Subtype.ext
    change a.val.compTendsto L (linear_tendsto_zero L) = _
    rw [← a.representative_germ]
    rfl
  let J := Ideal.comap e.symm I
  have t : e a ∈ J := by
    change e.symm (e a) ∈ I
    rwa [RingEquiv.symm_apply_apply]
  rw [he',he,← hv] at t
  have hm : polynomial P ∈ J := by
    simpa only [← mul_assoc,Units.inv_mul,one_mul] using J.mul_mem_left (↑v⁻¹) t
  exact transport L (distinguished J P hP hc hm ind)

theorem primes (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] : All V := by
  generalize hn : Module.finrank ℂ V = n
  induction n generalizing V with
  | zero =>
    have : Subsingleton V := Module.finrank_zero_iff.mp hn
    exact point
  | succ n ih =>
    let L : ((Fin n → ℂ) × ℂ) ≃L[ℂ] V :=
      ContinuousLinearEquiv.ofFinrankEq (by simp [hn, Module.finrank_prod])
    intro I hI
    apply transport L
    exact step (ih (Fin n → ℂ) (by simp)) _ (Ideal.comap_isPrime _ I)
end Oka.Nullstellensatz
