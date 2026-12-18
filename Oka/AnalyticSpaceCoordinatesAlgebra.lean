module

public import Oka.AnalyticEvaluationRealization

/-! Coordinates generating the maximal ideal determine local maps to separated local rings. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000


namespace Coordinates


variable {R C : Type} [CommRing R] [CommRing C] {I : Type} [Fintype I]

theorem congruent (α β : R →+* C) (K : Ideal C) (v : I → R)
    (t : ∀ s, ∃ r, α r = β r ∧ s - r ∈ Ideal.span (range v))
    (h : ∀ i, α (v i) = β (v i)) (m : ∀ i, β (v i) ∈ K)
    (n : ℕ) (s : R) : α s - β s ∈ K ^ n := by
  induction n generalizing s with
  | zero => rw [pow_zero,Ideal.one_eq_top]; trivial
  | succ n ih =>
    obtain ⟨r,e,k⟩ := t s
    obtain ⟨u,z⟩ := Ideal.mem_span_range_iff_exists_fun.mp k
    have j : α s - β s = α (s - r) - β (s - r) := by rw [map_sub,map_sub,e]; abel
    rw [j,← z,map_sum,map_sum,← Finset.sum_sub_distrib,pow_succ]
    refine Ideal.sum_mem _ fun i _ => ?_
    rw [map_mul,map_mul,h,← sub_mul]
    exact Ideal.mul_mem_mul (ih _) (m i)

theorem determined [IsNoetherianRing C] [IsLocalRing C]
    (α β : R →+* C) (K : Ideal C) (hk : K ≠ ⊤) (v : I → R)
    (t : ∀ s, ∃ r, α r = β r ∧ s - r ∈ Ideal.span (range v))
    (h : ∀ i, α (v i) = β (v i)) (m : ∀ i, β (v i) ∈ K) :
    α = β :=
  RingHom.ext fun s => AnalyticEvaluation.separate hk fun n =>
    Ideal.Quotient.eq.mpr (congruent α β K v t h m n s)
end Coordinates
end Oka.Grauert.AnalyticSpace
