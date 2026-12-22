module

public import ANNS.ChapterIII.PerezDenseOrbits
public import Mathlib.Topology.Sequences
public import Mathlib.Order.Filter.Cofinite
import Mathlib.Tactic.Choose

/-! # ANNS III.3.30. Approaching a boundary fixed point in unbounded integer time -/

@[expose] public section

open Set TopologicalSpace Filter MeasureTheory
open scoped Topology

namespace ANNS.ChapterIII.Dynamics.Perez

variable {X : Type*} [TopologicalSpace X] (T : X ≃ₜ X) {x z : X}

/-- Every integer iterate fixes a fixed point, including every inverse iterate. -/
theorem fixed_zpow (hz : T z = z) (k : ℤ) : (T ^ k) z = z := by
  have pos (n : ℕ) : (T ^ n) z = z := by
    induction n with
    | zero => rw [pow_zero, Homeomorph.one_apply]
    | succ n ih => rw [pow_succ, Homeomorph.mul_apply, hz, ih]
  cases k with
  | ofNat n =>
    change (T ^ (n : ℤ)) z = z
    rw [zpow_natCast, pos]
  | negSucc n =>
    rw [zpow_negSucc, Homeomorph.inv_apply]
    exact (T ^ (n + 1)).symm_apply_eq.mpr (pos (n + 1)).symm

theorem zpow_ne_fixed (hz : T z = z) (hx : x ≠ z) (k : ℤ) : (T ^ k) x ≠ z :=
  fun h => hx ((T ^ k).injective (h.trans (fixed_zpow T hz k).symm))

/-- A sequence of iterates approaching a fixed point from any other orbit
escapes every bounded interval of integer times. -/
theorem times_escape [T1Space X] (hz : T z = z) (hx : x ≠ z)
    {u : ℕ → ℤ} (hlim : Tendsto (fun i => (T ^ u i) x) atTop (𝓝 z)) :
    Tendsto (fun i => (u i).natAbs) atTop atTop := by
  have htime : Tendsto u atTop cofinite := by
    refine le_cofinite_iff_eventually_ne.mpr fun k => ?_
    rw [eventually_map]
    exact (hlim.eventually_ne (zpow_ne_fixed T hz hx k).symm).mono
      fun _ h e => h (congrArg (fun j : ℤ => (T ^ j) x) e)
  have habs : Tendsto Int.natAbs cofinite cofinite := by
    apply Tendsto.cofinite_of_finite_preimage_singleton
    intro n
    apply ((Set.finite_singleton (n : ℤ)).insert (-(n : ℤ))).subset
    intro k hk
    change k.natAbs = n at hk
    simp only [mem_insert_iff, mem_singleton_iff]
    omega
  rw [Nat.cofinite_eq_atTop] at habs
  exact habs.comp htime

variable [T1Space X] [FrechetUrysohnSpace X]

/-- The concluding observation after III.3.30. No sign restriction on the times
is needed or imposed. -/
theorem approaches_fixed (hz : T z = z) (hx : x ≠ z) (hd : x ∈ denseOrbits T) :
    ∃ u : ℕ → ℤ, Tendsto (fun i => (u i).natAbs) atTop atTop ∧
      Tendsto (fun i => (T ^ u i) x) atTop (𝓝 z) := by
  have hc : z ∈ closure (range fun n : ℤ => (T ^ n) x) := hd z
  obtain ⟨a, ha, hl⟩ := mem_closure_iff_seq_limit.mp hc
  have ha' : ∀ i, ∃ n : ℤ, (T ^ n) x = a i := ha
  choose u hu using ha'
  have hlim : Tendsto (fun i => (T ^ u i) x) atTop (𝓝 z) := by
    rw [show (fun i => (T ^ u i) x) = a from funext hu]
    exact hl
  exact ⟨u, times_escape T hz hx hlim, hlim⟩

theorem exists_approach [Nontrivial X] (hz : T z = z) (hd : Dense (denseOrbits T)) :
    ∃ x ∈ denseOrbits T, x ≠ z ∧ ∃ u : ℕ → ℤ, Tendsto (fun i => (u i).natAbs) atTop atTop ∧
      Tendsto (fun i => (T ^ u i) x) atTop (𝓝 z) := by
  obtain ⟨y, hy⟩ := exists_ne z
  obtain ⟨x, hdense, hx⟩ := hd.exists_mem_open
    (isClosed_singleton (x := z)).isOpen_compl ⟨y, hy⟩
  exact ⟨x, hdense, hx, approaches_fixed T hz hx hdense⟩

end ANNS.ChapterIII.Dynamics.Perez
