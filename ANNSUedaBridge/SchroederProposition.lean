module

public import ANNSUedaBridge.SchroederLifting

/-! # ANNS IV.8.11. The obstruction of the prescribed lower conjugacy -/

@[expose] public section
noncomputable section
open Set Function Filter Asymptotics
open scoped Topology Classical
open ANNS.ChapterIII.Dynamics.Schroeder
namespace ANNS.ChapterIV.Conjugacy

set_option maxHeartbeats 1050000
set_option Elab.async false

variable {n : ℕ} {l a b : ℂ} {u : Jet n} {f h g : ℂ → ℂ}

/-- The class in (320), calculated using the discrepancy of any chosen lift. -/
def Obs (f : ℂ → ℂ) (l : ℂ) (h : ℂ → ℂ) (n : ℕ) : H1 l n :=
  obstruction l n (coefficient f l h n)

theorem fixed_polynomial (hn : 2 ≤ n) (hl : l ≠ 0) (hf : AnalyticAt ℂ f 0)
    (h0 : f 0 = 0) (hd : deriv f 0 = l) (hz : polynomial u 0 = 0)
    (ht : deriv (polynomial u) 0 = 1) (he : Solves f l (polynomial u) n) :
    Fixed (series f) l u := by
  have v := fixed_of_analytic hn hl hf h0 hd (polynomial_expansion u).analyticAt hz ht he
  rwa [(represents_polynomial u).jet_eq] at v

namespace Fixed
variable (v : Fixed (series f) l u)
include v

theorem obs_lift (hf : AnalyticAt ℂ f 0) (w : Represents u h) :
    Obs f l h n = obs (series f) l u := by
  rw [Obs, v.coefficient_change hf w, obstruction_change v.degree v.nonzero, obs]

theorem obs_iff (hf : AnalyticAt ℂ f 0) (w : Represents u h) :
    Obs f l h n = 0 ↔ ∃ g, Represents u g ∧ Solves f l g (n+1) := by
  rw [v.obs_lift hf w, v.vanishes hf]

theorem prescribed (hf : AnalyticAt ℂ f 0) (w : Represents u h) :
    Obs f l h n = 0 ↔ ∃ b, Solves f l (corrected u b) (n+1) := by
  rw [v.obs_lift hf w, v.zero_iff]
  exact exists_congr fun _ => v.equation.trans (v.equation_319 hf).symm

theorem differences_of_lifts (hf : AnalyticAt ℂ f 0)
    (w : Represents u h) (hh : Solves f l h (n+1)) :
    (fun g : ℂ → ℂ => (series g).coeff n - (series h).coeff n) ''
      {g | Represents u g ∧ Solves f l g (n+1)} = ↑(LinearMap.ker (delta l n)) := by
  have ha := (v.extension_iff hf w).mp hh
  ext x
  constructor
  · rintro ⟨g,⟨hg,he⟩,rfl⟩
    exact (correction_iff_sub_mem v.degree v.nonzero ha).mp ((v.extension_iff hf hg).mp he)
  · intro hx
    let b := x + (series h).coeff n
    have hb : (l^n - l) * b = remainder (series f) u := by
      apply (correction_iff_sub_mem v.degree v.nonzero ha).mpr
      dsimp only [b]
      rw [add_sub_cancel_right]
      exact hx
    refine ⟨corrected u b, ⟨represents_corrected u b, (v.equation_319 hf).mpr hb⟩, ?_⟩
    change (series (corrected u b)).coeff n - (series h).coeff n = x
    rw [series_eq (corrected_expansion u b), lift_at]
    exact add_sub_cancel_right _ _

end Fixed

/-- Proposition IV.8.11 (ANNS v1.2, p. 678). The *same* prescribed
jet u appears in all three clauses. Both the extension and the
discrepancy are tested on holomorphic representatives. -/
theorem proposition_8_11 (hn : 2 ≤ n) (hl : l ≠ 0) (hf : AnalyticAt ℂ f 0)
    (h0 : f 0 = 0) (hd : deriv f 0 = l) (hz : polynomial u 0 = 0)
    (ht : deriv (polynomial u) 0 = 1) (he : Solves f l (polynomial u) n) :
    (∀ g, Represents u g → Obs f l g n = Obs f l (polynomial u) n) ∧
    (Obs f l (polynomial u) n = 0 ↔ ∃ g, Represents u g ∧ Solves f l g (n+1)) ∧
    (∀ a, Solves f l (corrected u a) (n+1) →
      (fun b => b - a) '' {b | Solves f l (corrected u b) (n+1)} =
        ↑(LinearMap.ker (delta l n))) := by
  have v := fixed_polynomial hn hl hf h0 hd hz ht he
  exact ⟨fun _ w => (v.obs_lift hf w).trans (v.obs_lift hf (represents_polynomial u)).symm,
    v.obs_iff hf (represents_polynomial _), fun _ => v.differences_analytic hf⟩

end ANNS.ChapterIV.Conjugacy
