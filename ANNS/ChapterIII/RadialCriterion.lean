module

public import ANNS.ChapterIII.LeadingTerm

/-! # ANNS III.2.61. Characterization of powers of the maximal ideal by holomorphic lines -/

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

theorem radial_homogeneous {f : E → ℂ} (hf : AnalyticAt ℂ f 0)
    (h : ∀ (t : ℂ) (v : E), f (t • v) = t^k * f v) {v : E} (hv : f v ≠ 0) :
    radial (ofFun f hf) v = k := by
  rw [radial_fun]
  have hf' : AnalyticAt ℂ (f ∘ ray v) 0 :=
    (show AnalyticAt ℂ f (ray v 0) by rw [ray_zero]; exact hf).comp (ray_analytic v)
  refine hf'.analyticOrderAt_eq_natCast.mpr ⟨fun _ ↦ f v,analyticAt_const,hv,?_⟩
  exact Eventually.of_forall fun z ↦ by rw [sub_zero,smul_eq_mul]; exact h z v

variable [FiniteDimensional ℂ E]

theorem initial_linear (ha : a ∈ maximal E) : Initial 1 a := by
  let e := (Module.finBasis ℂ E).equivFun.toContinuousLinearEquiv
  obtain ⟨c,rfl⟩ := expansion e ha
  exact Initial.sum _ _ fun i ↦ (initial_const (c i)).mul (initial_coord e i)
    (by simp [Ideal.one_eq_top]) (by rw [pow_one]; exact coord_mem e i)

theorem initial_power (ha : a ∈ maximal E ^ k) : Initial k a := by
  induction k generalizing a with
  | zero => exact initial_const a
  | succ k ih =>
    rw [pow_succ] at ha
    refine Submodule.mul_induction_on ha ?_ ?_
    · intro x hx y hy
      exact (ih hx).mul (initial_linear hy) hx (by rwa [pow_one])
    intro x y hx hy
    exact hx.add hy

theorem mem_iff_radial : a ∈ maximal E ^ k ↔ ∀ v : E, (k : ℕ∞) ≤ radial a v := by
  refine ⟨radial_le,?_⟩
  induction k with
  | zero => simp [Ideal.one_eq_top]
  | succ k ih =>
    intro h
    have ha := ih fun v ↦ le_trans (by exact_mod_cast Nat.le_succ k) (h v)
    obtain ⟨f,hf,hhom,he⟩ := initial_power ha
    have hz (v : E) : f v = 0 := by
      by_contra hn
      have hl := (le_min (h v) (radial_le he v)).trans (radial_sub a _ v)
      rw [sub_sub_cancel,radial_homogeneous hf hhom hn] at hl
      exact (Nat.not_succ_le_self k) (by exact_mod_cast hl)
    have hf0 : ofFun f hf = 0 :=
      Subtype.ext (Germ.coe_eq.mpr (Eventually.of_forall hz))
    rwa [hf0,sub_zero] at he

end ANNS.ChapterIII.VanishingOrder
