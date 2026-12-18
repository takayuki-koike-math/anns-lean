module

public import Oka.ForsterDualCriterion

/-! Normalized covectors test membership in an arbitrary span, even when the span is a proper subspace. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Forster
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein AnalyticSpace ComplexStalk LocalRank
variable {X : AnalyticSpace} {M : SheafOfModules.{0} X.R} {n d : ℕ} {x : X}

theorem span_of_tests {J : Type} (u : J → Fin n → ℂ) (w : Fin n → ℂ)
    (e : ∀ (r : Fin n) (v : DualChart r), (∑ j, normalized r v j * w j) ≠ 0 →
      ∃ k, (∑ j, normalized r v j * u k j) ≠ 0) :
    w ∈ Submodule.span ℂ (Set.range u) := by
  let S := Submodule.span ℂ (Set.range u)
  by_contra h
  have t : S.mkQ w ≠ 0 := fun a => h ((Submodule.Quotient.mk_eq_zero S).mp a)
  obtain ⟨g,hg⟩ := Module.Projective.exists_dual_ne_zero ℂ t
  let f := g.comp S.mkQ
  have hf : f w ≠ 0 := hg
  obtain ⟨r,hr⟩ : ∃ r : Fin n, f (Pi.single r 1) ≠ 0 := by
    by_contra! m
    apply hf
    rw [dual_formula]
    simp [m]
  let v : DualChart r := fun j => f (Pi.single j.val 1) / f (Pi.single r 1)
  have he (i : Fin n) : normalized r v i = f (Pi.single i 1) / f (Pi.single r 1) := by
    by_cases k : i = r
    · simp [normalized,k,div_self hr]
    · simp [normalized,k,v]
  have hf' (z : Fin n → ℂ) : (∑ j, normalized r v j * z j) = f z / f (Pi.single r 1) := by
    simp only [he,div_mul_eq_mul_div,← Finset.sum_div,← dual_formula]
  obtain ⟨k,hk⟩ := e r v ((hf' w).symm ▸ div_ne_zero hf hr)
  have z : S.mkQ (u k) = 0 := (Submodule.Quotient.mk_eq_zero S).mpr
    (Submodule.subset_span (Set.mem_range_self k))
  exact hk ((hf' _).trans (by simp [f,z]))
end Oka.Grauert.Forster
