module

public import ANNSUedaBridge.SchroederJetKernel
public import ANNSUedaBridge.SchroederInitial

/-! # ANNS IV.8.11. Resonance and the first step of the lifting criterion -/

@[expose] public section
noncomputable section
open Set Function Filter Asymptotics
open scoped Topology Classical
open ANNS.ChapterIII.Dynamics.Schroeder
namespace ANNS.ChapterIV.Conjugacy

set_option maxHeartbeats 1050000
set_option Elab.async false

variable {n : ℕ} {p : Series} {l a b : ℂ} {u : Jet n} {f : ℂ → ℂ}

namespace Fixed
variable (v : Fixed (series f) l u)
include v

theorem unique_coefficient (hf : AnalyticAt ℂ f 0) (d : l^(n-1) ≠ 1) :
    Solves f l (corrected u b) (n+1) ↔ b = remainder (series f) u / (l^n - l) :=
  (v.equation_319 hf).trans (correction_iff_nonresonant v.degree v.nonzero d)

theorem exists_unique (hf : AnalyticAt ℂ f 0) (d : l^(n-1) ≠ 1) :
    ∃! b : ℂ, Solves f l (corrected u b) (n+1) :=
  ⟨_, (v.unique_coefficient hf d).mpr rfl, fun _ => (v.unique_coefficient hf d).mp⟩

theorem free_coefficient (hf : AnalyticAt ℂ f 0) (d : l^(n-1) = 1) :
    Solves f l (corrected u b) (n+1) ↔ remainder (series f) u = 0 :=
  (v.equation_319 hf).trans (correction_iff_resonant v.degree d)

theorem resonant_obstruction (d : l^(n-1) = 1) :
    obs (series f) l u = 0 ↔ remainder (series f) u = 0 := by
  rw [v.zero_iff]
  exact ⟨fun ⟨_,h⟩ => (v.resonant d).mp h, fun h => ⟨0,(v.resonant d).mpr h⟩⟩

end Fixed

/-- The initial jet, including the empty sum when n=2. -/
def initial : Jet 2 := jet 2 (series id)

theorem polynomial_initial : polynomial initial = id := by
  funext z
  have h : AnalyticAt ℂ (id : ℂ → ℂ) 0 := analyticAt_id
  obtain ⟨hz,hd⟩ := exponent (has_series h)
  rw [initial, ← sum_below, FormalMultilinearSeries.partialSum]
  simp [Finset.sum_range_succ, hz, hd]

theorem corrected_initial (b : ℂ) : corrected initial b = shear 2 b := by
  funext z
  rw [corrected, polynomial_initial]
  rfl

theorem initial_fixed (hl : l ≠ 0) (hf : AnalyticAt ℂ f 0) (h0 : f 0 = 0)
    (hd : deriv f 0 = l) : Fixed (series f) l initial := by
  apply fixed_of_analytic (by decide : 2 ≤ 2) hl hf h0 hd analyticAt_id rfl (by simp)
  exact hd ▸ linear_part hf h0

/-- The coefficient r₂ of (318) is the Taylor coefficient a₂ of f. -/
theorem Fixed.second {u : Jet 2} (v : Fixed p l u) : remainder p u = p.coeff 2 :=
  two _ v.one _

theorem second_equation (hl : l ≠ 0) (hf : AnalyticAt ℂ f 0) (h0 : f 0 = 0)
    (hd : deriv f 0 = l) :
    Solves f l (shear 2 b) 3 ↔ (l^2-l)*b = (series f).coeff 2 := by
  have v := initial_fixed hl hf h0 hd
  rw [← corrected_initial, ← v.second]
  exact v.equation_319 hf

theorem second_coefficient (hl : l ≠ 0) (hf : AnalyticAt ℂ f 0) (h0 : f 0 = 0)
    (hd : deriv f 0 = l) (h : l ≠ 1) :
    Solves f l (shear 2 b) 3 ↔ b = (series f).coeff 2 / (l^2-l) :=
  (second_equation hl hf h0 hd).trans
    (correction_iff_nonresonant (by decide) hl (by simpa using h))

theorem second_remainder (hl : l ≠ 0) (hf : AnalyticAt ℂ f 0) (h0 : f 0 = 0)
    (hd : deriv f 0 = l) (e : Order 3 (fun z => f z - l*z - a*z^2)) :
    (series f).coeff 2 = a := by
  have v := initial_fixed hl hf h0 hd
  have t := v.represents_318 hf
  rw [polynomial_initial, v.second] at t
  exact leading_unique (f := fun z => f z - l*z) t e

end ANNS.ChapterIV.Conjugacy
