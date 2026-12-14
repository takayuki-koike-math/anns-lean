module

public import ANNS.ChapterI.RootMatching

/-! # Exercise I.1(ii). The minimum over permutations of the sup distance. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace

namespace ANNS.RootContinuity.Rouche

open Filter Topology Complex Metric Polynomial
open scoped BigOperators
variable {n : ℕ}

def optimal (z w : Fin n → ℂ) : Equiv.Perm (Fin n) :=
  (Finset.exists_min_image Finset.univ (fun σ : Equiv.Perm (Fin n) ↦ dist (w ∘ σ) z)
    Finset.univ_nonempty).choose

def cost (z w : Fin n → ℂ) : ℝ := dist (w ∘ optimal z w) z

theorem cost_le (z w : Fin n → ℂ) (σ : Equiv.Perm (Fin n)) : cost z w ≤ dist (w ∘ σ) z :=
  (Finset.exists_min_image Finset.univ (fun σ : Equiv.Perm (Fin n) ↦ dist (w ∘ σ) z)
    Finset.univ_nonempty).choose_spec.2 σ (Finset.mem_univ _)

theorem cost_nonneg (z w : Fin n → ℂ) : 0 ≤ cost z w := dist_nonneg

theorem cost_le_dist (z w : Fin n → ℂ) : cost z w ≤ dist w z :=
  cost_le z w (Equiv.refl _)

theorem cost_comm_le (z w : Fin n → ℂ) : cost z w ≤ cost w z := by
  let σ := optimal w z
  refine (cost_le z w σ.symm).trans ((dist_pi_le_iff (cost_nonneg w z)).mpr ?_)
  intro i
  have h := (dist_pi_le_iff (cost_nonneg w z)).mp (le_refl (cost w z) :
    dist (z ∘ σ) w ≤ cost w z) (σ.symm i)
  simpa [dist_comm,σ] using h

theorem cost_comm (z w : Fin n → ℂ) : cost z w=cost w z :=
  le_antisymm (cost_comm_le z w) (cost_comm_le w z)

theorem cost_triangle (z w u : Fin n → ℂ) : cost z u ≤ cost z w+cost w u := by
  let σ := optimal z w
  let τ := optimal w u
  refine (cost_le z u (σ.trans τ)).trans
    ((dist_pi_le_iff (add_nonneg (cost_nonneg _ _) (cost_nonneg _ _))).mpr ?_)
  intro i
  have hx := (dist_pi_le_iff (cost_nonneg z w)).mp
    (le_refl (cost z w) : dist (w ∘ σ) z ≤ cost z w) i
  have hy := (dist_pi_le_iff (cost_nonneg w u)).mp
    (le_refl (cost w u) : dist (u ∘ τ) w ≤ cost w u) (σ i)
  rw [add_comm]
  exact (dist_triangle _ _ _).trans (add_le_add hy hx)

theorem perm_coefficients (z : Fin n → ℂ) (σ : Equiv.Perm (Fin n)) :
    coefficients (z ∘ σ)=coefficients z :=
  (coefficients_eq_iff_perm _ _).mpr (σ.ofFn_comp_perm z)

theorem cost_zero_iff (z w : Fin n → ℂ) : cost z w=0 ↔ coefficients z=coefficients w := by
  constructor
  · intro h
    have he : w ∘ optimal z w=z := dist_eq_zero.mp h
    exact (congrArg coefficients he.symm).trans (perm_coefficients w _)
  · intro h
    by_contra hn
    have hp : 0 < cost z w := lt_of_le_of_ne (cost_nonneg _ _) (Ne.symm hn)
    obtain ⟨σ,hσ⟩ := (eventually_match z hp).self_of_nhds w h.symm
    exact hσ.not_ge (cost_le z w σ)

theorem cost_congr {z z' w w' : Fin n → ℂ} (hz : coefficients z=coefficients z')
    (hw : coefficients w=coefficients w') : cost z w=cost z' w' := by
  have hle (a b u v : Fin n → ℂ) (ha : coefficients a=coefficients u)
      (hb : coefficients b=coefficients v) : cost a b ≤ cost u v := by
    calc
      cost a b ≤ cost a u+(cost u v+cost v b) :=
        (cost_triangle a u b).trans (add_le_add le_rfl (cost_triangle u v b))
      _ = cost u v := by
        rw [(cost_zero_iff _ _).mpr ha,(cost_zero_iff _ _).mpr hb.symm,zero_add,add_zero]
  exact le_antisymm (hle _ _ _ _ hz hw) (hle _ _ _ _ hz.symm hw.symm)

end ANNS.RootContinuity.Rouche
