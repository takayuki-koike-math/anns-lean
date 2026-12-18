module

public import Oka.DepthParameters
public import Mathlib.RingTheory.RegularLocalRing.Defs

/-! Regular systems and rigidity of equal-dimensional quotients of finite-dimensional domains. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.SmoothLocus
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 250000
open Depth IsLocalRing
open scoped ENat
variable {R S : Type} [CommRing R] [CommRing S] {n : ℕ}

theorem regular_of_parameters [IsLocalRing R] [IsNoetherianRing R]
    (h : HasParameters R n) : IsRegularLocalRing R := by
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  rw [h.dimension]
  obtain ⟨l,rfl,_,e⟩ := h
  rw [← e]
  have z : {x : R | x ∈ l}.ncard ≤ l.length := by
    simpa only [List.coe_toFinset, Set.ncard_coe_finset] using
      (show (↑l.toFinset : Set R).ncard ≤ l.length by
        rw [Set.ncard_coe_finset]
        exact l.toFinset_card_le)
  exact Nat.cast_le.mpr ((Submodule.spanFinrank_span_le_ncard_of_finite
    (List.finite_toSet l)).trans z)

theorem injective_of_surjective [IsDomain R] (f : R →+* S) (h : Function.Surjective f)
    (b : ringKrullDim R ≤ n) (t : (n : WithBot ℕ∞) ≤ ringKrullDim S) :
    Function.Injective f := by
  rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
  intro r hr
  by_contra hn
  let I := Ideal.span ({r} : Set R)
  have k : I ≤ RingHom.ker f := (Ideal.span_singleton_le_iff_mem _).mpr hr
  let g := Ideal.Quotient.lift I f (fun _ a => k a)
  have u : Function.Surjective g := by
    intro s
    obtain ⟨z,rfl⟩ := h s
    exact ⟨Ideal.Quotient.mk I z,rfl⟩
  have l : (n : WithBot ℕ∞) + 1 ≤ n :=
    (add_le_add_left (t.trans (ringKrullDim_le_of_surjective g u)) 1).trans
      ((ringKrullDim_quotient_succ_le_of_nonZeroDivisor
        (mem_nonZeroDivisors_of_ne_zero hn)).trans b)
  exact (Nat.not_succ_le_self n) (Nat.cast_le.mp (by rwa [Nat.cast_succ] :
    ((n+1 : ℕ) : WithBot ℕ∞) ≤ n))
end Oka.Grauert.AnalyticSpace.SmoothLocus
