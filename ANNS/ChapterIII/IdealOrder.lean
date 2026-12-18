module

public import ANNS.ChapterIII.LocalGerms
public import Mathlib.Analysis.Analytic.Order

/-! # ANNS III.2.61. The intrinsic order at a point of a locally ringed space -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

namespace ANNS.ChapterIII.VanishingOrder

open Oka (HolGerm)
open Oka.HolGerm Oka.Grauert.Cut Filter Set
open scoped Topology Classical ENat

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type} [Fintype ι] {n m k : ℕ} {a b : HolGerm E}

section Rings

variable {R S : Type*} [CommRing R] [CommRing S]

def order (I : Ideal R) (x : R) : ℕ∞ :=
  ⨆ (j : ℕ) (_ : x ∈ I ^ j), (j : ℕ∞)

theorem le_order {I : Ideal R} {x : R} : (k : ℕ∞) ≤ order I x ↔ x ∈ I ^ k := by
  refine ⟨?_,fun hx ↦ le_iSup₂_of_le k hx le_rfl⟩
  cases k with
  | zero => simp [Ideal.one_eq_top]
  | succ k =>
    intro h
    by_contra hn
    have he : order I x ≤ (k : ℕ∞) := by
      refine iSup₂_le fun j hj ↦ ?_
      exact_mod_cast (show j ≤ k by
        by_contra! hlt
        exact hn ((Ideal.pow_le_pow_right hlt) hj))
    exact Nat.not_succ_le_self k (by exact_mod_cast h.trans he)

theorem order_zero (I : Ideal R) : order I 0 = ⊤ :=
  ENat.eq_of_forall_natCast_le_iff fun j ↦ by rw [le_order]; simp

theorem order_equiv (e : R ≃+* S) (I : Ideal R) (x : R) :
    order (I.map e.toRingHom) (e x) = order I x := by
  apply ENat.eq_of_forall_natCast_le_iff
  intro k
  rw [le_order,le_order,← Ideal.map_pow,Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective]
  exact ⟨fun ⟨z,hz,h⟩ ↦ e.injective h ▸ hz,fun h ↦ ⟨x,h,rfl⟩⟩

variable [IsLocalRing R] [IsLocalRing S]
open IsLocalRing

def pointOrder (x : R) : ℕ∞ := order (maximalIdeal R) x

theorem le_pointOrder {x : R} :
    (k : ℕ∞) ≤ pointOrder x ↔ x ∈ maximalIdeal R ^ k := le_order

theorem pointOrder_equiv (e : R ≃+* S) (x : R) :
    pointOrder (e x) = pointOrder x := by
  unfold pointOrder
  rw [← map_maximalIdeal_of_surjective e.toRingHom e.surjective]
  exact order_equiv e _ x

theorem order_top {T : Type*} [CommRing T] [IsLocalRing T] [IsNoetherianRing T]
    {I : Ideal T} (hi : I ≠ ⊤) {b : T} : order I b = ⊤ ↔ b = 0 := by
  refine ⟨fun h ↦ ?_,fun e ↦ e ▸ order_zero _⟩
  have hc : b ∈ ⨅ j : ℕ, I ^ j :=
    Ideal.mem_iInf.mpr fun j ↦ le_order.mp (by rw [h];exact le_top)
  rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ hi] at hc
  exact hc

theorem pointOrder_eq_top [IsNoetherianRing R] {x : R} :
    pointOrder x = ⊤ ↔ x = 0 :=
  order_top (maximalIdeal.isMaximal R).ne_top

end Rings

end ANNS.ChapterIII.VanishingOrder
