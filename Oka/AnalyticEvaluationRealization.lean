module

public import Oka.JetKrull

/-! Realization of ring maps to all finite orders in a separated Noetherian local algebra. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticEvaluation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
variable {R C : Type} [CommRing R] [CommRing C] {K : Ideal C}

theorem separate [IsLocalRing C] [IsNoetherianRing C]
    (k : K ≠ ⊤) {x y : C}
    (h : ∀ n : ℕ, Ideal.Quotient.mk (K ^ n) x = Ideal.Quotient.mk (K ^ n) y) : x = y := by
  apply sub_eq_zero.mp
  change x - y ∈ (⊥ : Ideal C)
  rw [← Ideal.iInf_pow_eq_bot_of_isLocalRing K k, Ideal.mem_iInf]
  exact fun n => Ideal.Quotient.eq.mp (h n)

theorem realize [IsLocalRing C] [IsNoetherianRing C]
    (k : K ≠ ⊤) (θ : ∀ n : ℕ, R →+* C ⧸ (K ^ n))
    (h : ∀ r, ∃ c : C, ∀ n, Ideal.Quotient.mk (K ^ n) c = θ n r) :
    ∃! f : R →+* C, ∀ r n, Ideal.Quotient.mk (K ^ n) (f r) = θ n r := by
  choose f hf using h
  let g : R →+* C :=
    { toFun := f
      map_one' := separate k fun n => by rw [hf,map_one,map_one]
      map_mul' := fun x y => separate k fun n => by rw [hf,map_mul,map_mul,hf,hf]
      map_zero' := separate k fun n => by rw [hf,map_zero,map_zero]
      map_add' := fun x y => separate k fun n => by rw [hf,map_add,map_add,hf,hf] }
  refine ⟨g,hf,fun j hj => RingHom.ext fun r => separate k fun n => ?_⟩
  exact (hj r n).trans (hf r n).symm

theorem nilpotent (K : Ideal C) (n : ℕ) :
    (K.map (Ideal.Quotient.mk (K ^ n))) ^ n = ⊥ := by
  rw [← Ideal.map_pow,Ideal.map_eq_bot_iff_le_ker]
  exact fun _ h => Ideal.Quotient.eq_zero_iff_mem.mpr h

theorem nil_at_level (K : Ideal C) {u : R →+* C} {J : Ideal R}
    (h : ∀ s ∈ J, u s ∈ K) (n : ℕ) :
    J ^ n ≤ RingHom.ker ((Ideal.Quotient.mk (K ^ n)).comp u) := by
  have t : J.map u ≤ K := Ideal.map_le_iff_le_comap.mpr h
  have e : (J ^ n).map u ≤ K ^ n := by
    rw [Ideal.map_pow]
    exact Ideal.pow_right_mono t n
  exact fun _ hy => Ideal.Quotient.eq_zero_iff_mem.mpr (e (Ideal.mem_map_of_mem u hy))
end Oka.Grauert.AnalyticEvaluation
