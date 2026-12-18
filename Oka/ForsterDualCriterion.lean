module

public import Oka.ForsterCovectors

/-! A finite family spans if it has no common zero on any chart of the projective dual. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Forster
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein AnalyticSpace ComplexStalk LocalRank
variable {X : AnalyticSpace} {M : SheafOfModules.{0} X.R} {n d : ℕ} {x : X}

variable {J : Type}

theorem dual_formula (f : (Fin n → ℂ) →ₗ[ℂ] ℂ) (u : Fin n → ℂ) :
    f u = ∑ j, f (Pi.single j 1) * u j := by
  have h : (∑ j, u j • (Pi.single j (1 : ℂ) : Fin n → ℂ)) = u := by
    funext i
    rw [Finset.sum_apply,Finset.sum_eq_single i]
    · simp
    · intro j _ g
      simp [Pi.single_eq_of_ne g.symm]
    · simp
  conv => lhs; rw [← h,map_sum]
  exact Finset.sum_congr rfl fun j _ => (map_smul f _ _).trans (mul_comm _ _)

theorem span_criterion (u : J → Fin n → ℂ)
    (e : ∀ (r : Fin n) (v : DualChart r), ∃ k, (∑ j, normalized r v j * u k j) ≠ 0) :
    Submodule.span ℂ (Set.range u) = ⊤ := by
  by_contra h
  obtain ⟨f,hf,l⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr h)
  obtain ⟨r,hr⟩ : ∃ r : Fin n, f (Pi.single r 1) ≠ 0 := by
    by_contra! m
    apply hf
    apply LinearMap.ext
    intro x
    rw [dual_formula]
    simp [m]
  let v : DualChart r := fun j => f (Pi.single j.val 1) / f (Pi.single r 1)
  have he (i : Fin n) : normalized r v i = f (Pi.single i 1) / f (Pi.single r 1) := by
    by_cases k : i = r
    · simp [normalized,k,div_self hr]
    · simp [normalized,k,v]
  obtain ⟨k,t⟩ := e r v
  have hk : f (u k) = 0 := l (Submodule.subset_span (Set.mem_range_self k))
  apply t
  simp only [he,div_mul_eq_mul_div,← Finset.sum_div,← dual_formula,hk,zero_div]
end Oka.Grauert.Forster
