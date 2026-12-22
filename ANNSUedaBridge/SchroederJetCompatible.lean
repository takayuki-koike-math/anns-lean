module

public import ANNSUedaBridge.SchroederJetCases

/-! # ANNS IV.8.11. Compatibility with the formal conjugacy of (252) -/

@[expose] public section
noncomputable section
open Set Function Filter Asymptotics
open scoped Topology Classical
open ANNS.ChapterIII.Dynamics.Schroeder
namespace ANNS.ChapterIV.Conjugacy

set_option maxHeartbeats 1050000
set_option Elab.async false

variable {n i : ℕ} {p q t : Series} {l : ℂ} {b : ℕ → ℂ} {u : Jet n}

/-- Agreement to every order, with the original lower jet prescribed. -/
def FormalExtension (p : Series) (l : ℂ) (u : Jet n) (q : Series) : Prop :=
  jet n q = u ∧ p.comp q = q.compContinuousLinearMap (dilation l)

namespace Fixed

variable (v : Fixed p l u)
include v

theorem agrees_with_recursion (d : Nonresonant l) (s : Recursion p.coeff l b) :
    jet n (expansion b) = u := by
  have h (i : ℕ) (hi : i < n) : b i = (lift u 0).coeff i := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      by_cases hi' : 2 ≤ i
      · have e := conjugates_iff.mp v.agrees i hi
        rw [defect_eq v.multiplier _ (by omega), sub_eq_zero] at e
        apply mul_left_cancel₀ (d.sub_ne hi')
        rw [s.step i hi', ← e]
        exact depends_on_earlier _ fun j hj => ih j hj (hj.trans hi)
      interval_cases i
      · exact s.zero.trans v.zero.symm
      exact s.one.trans v.one.symm
  funext i
  rw [jet, expansion_coeff, h i i.isLt, lift_lt _ _ i.isLt]

theorem compatible (d : Nonresonant l) :
    FormalExtension p l u (expansion (coefficients p.coeff l)) := by
  have s := recursion p.coeff d
  have h := v.agrees_with_recursion d s
  obtain ⟨hz,ho⟩ := v.normalized h
  refine ⟨h, (equation_iff v.origin v.multiplier hz ho).mpr ?_⟩
  rwa [expansion_coeff]

theorem unique_formal (d : Nonresonant l) : ∃! q : Series, FormalExtension p l u q := by
  refine ⟨_, v.compatible d, ?_⟩
  intro q h
  obtain ⟨hz,ho⟩ := v.normalized h.1
  have s := (equation_iff v.origin v.multiplier hz ho).mp h.2
  apply coefficient_ext
  intro i
  rw [expansion_coeff, Recursion.unique d s (recursion _ d)]

theorem formal_with_inverse (d : Nonresonant l) :
    ∃ q t : Series, FormalExtension p l u q ∧
      q.coeff 0 = 0 ∧ q.coeff 1 = 1 ∧ t.coeff 0 = 0 ∧ t.coeff 1 = 1 ∧
      t.comp q = FormalMultilinearSeries.id ℂ ℂ 0 ∧
      q.comp t = FormalMultilinearSeries.id ℂ ℂ 0 := by
  have h := v.compatible d
  obtain ⟨hz,ho⟩ := v.normalized h.1
  obtain ⟨t,s⟩ := inverse_exists hz ho
  exact ⟨_, t, h, hz, ho, s⟩

/-- The nonresonant solution keeps the prescribed jet at every later
stage, by using a single series for the whole tower. -/
theorem all_degrees (d : Nonresonant l) :
    ∃ q : Series, jet n q = u ∧ ∀ i : ℕ, Conjugates p l q i := by
  have h := v.compatible d
  exact ⟨_, h.1, fun i => congrArg (jet i) h.2⟩

end Fixed

end ANNS.ChapterIV.Conjugacy
