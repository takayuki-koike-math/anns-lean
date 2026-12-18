module

public import Oka.ForsterGlobalSpan
public import Oka.ForsterSupportDimension

/-! The Forster bound gives generators over the ring of global holomorphic functions. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Forster
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein AnalyticSpace ComplexStalk LocalRank AnalyticDimension AnalyticSets
variable {X : AnalyticSpace} {M N L : SheafOfModules.{0} X.R} {n d k j : ℕ} {x : X}
variable {E F K Z : Set X} {I J : Type} [Fintype I] [Fintype J]
variable {U : Set X}

variable (H : IsStein X.A) (m : Coherent X.R M)
include H m

theorem finite_iff_global :
    Module.Finite (Coeff X.R ⊤) (Sec M ⊤) ↔
      ∃ (r : ℕ) (s : Fin r → Sec M ⊤), Thickening.Generates M s := by
  rw [Module.finite_def,Submodule.fg_iff_exists_fin_generating_family]
  exact exists_congr fun _ => exists_congr fun s => global_iff H m s

theorem finite_global_iff (b : Bounded X.A (moduleSupport M) d) :
    Module.Finite (Coeff X.R ⊤) (Sec M ⊤) ↔ ∃ n : ℕ, BoundedBy M n :=
  (finite_iff_global H m).trans (finite_iff_on_support H m b)

theorem global_estimate (e : Estimate M k) :
    ∃ s : Fin k → Sec M ⊤, Submodule.span (Coeff X.R ⊤) (Set.range s) = ⊤ := by
  obtain ⟨s,t⟩ := generators_of_estimate H m e
  exact ⟨s,(global_iff H m s).mpr t⟩

theorem global_bound (b : Bounded X.A (moduleSupport M) d) (r : BoundedBy M n) :
    ∃ s : Fin (n+d) → Sec M ⊤, Submodule.span (Coeff X.R ⊤) (Set.range s) = ⊤ := by
  obtain ⟨s,t⟩ := generators_on_support H m b r
  exact ⟨s,(global_iff H m s).mpr t⟩
end Oka.Grauert.Forster
