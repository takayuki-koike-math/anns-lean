module

public import Oka.ForsterBasis
public import Oka.GenericFunctions
public import Oka.SteinDimension

/-! Affine charts of the projectivized space of covectors, used to avoid a redundant scalar parameter. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Forster
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein AnalyticSpace ComplexStalk LocalRank
variable {X : AnalyticSpace} {M : SheafOfModules.{0} X.R} {n d : ℕ} {x : X}

abbrev DualChart (r : Fin n) := {i : Fin n // i ≠ r} → ℂ

def normalized (r : Fin n) (v : DualChart r) (i : Fin n) : ℂ :=
  if h : i = r then 1 else v ⟨i,h⟩

theorem normalized_cont (r i : Fin n) : Continuous (fun v => normalized r v i) := by
  by_cases h : i = r
  · simp only [normalized,h]
    exact continuous_const
  simp only [normalized,dite_eq_right h]
  exact continuous_apply _

theorem normalized_diff (r i : Fin n) : Differentiable ℂ (fun v => normalized r v i) := by
  by_cases h : i = r
  · simp [normalized,h]
  simp only [normalized,dite_eq_right h]
  fun_prop

theorem enough (F : Frame M n) (h : Fintype.card F.I ≤ d) (r : Fin n) :
    Module.finrank ℝ (F.E × DualChart r) < 2 * Fintype.card (Fin (d + n)) := by
  have t := Fintype.card_subtype_lt (p := fun i => i ≠ r) (x := r) (not_not.mpr rfl)
  rw [Fintype.card_fin] at t
  rw [Module.finrank_prod,complex_card,complex_card,Fintype.card_fin]
  omega
end Oka.Grauert.Forster
