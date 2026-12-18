module

public import Oka.ForsterStalkGenerators
public import Oka.ForsterSpanning
public import Oka.SaturationFinite

/-! Finite tuples on a Stein space generate the sheaf exactly when they span the module of all global sections. -/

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

theorem global_iff (H : IsStein X.A) (m : Coherent X.R M) (s : I → Sec M ⊤) :
    Submodule.span (Coeff X.R ⊤) (Set.range s) = ⊤ ↔ Thickening.Generates M s := by
  have e := fun t => Saturation.range_iff X.T X.scalars s t H m X.coherent
  rw [spans_iff]
  constructor
  · intro g x
    apply global_span H m x s
    dsimp only
    intro t
    exact (e t).mp (by rw [g]; exact Submodule.mem_top) x
  intro g
  apply top_unique
  intro t _
  apply (e t).mpr
  intro x
  let _ := StalkModule.structureAt X.scalars M x
  have a : Uniformity.spanOf X.scalars s x = ⊤ := g x
  rw [a]
  exact Submodule.mem_top
end Oka.Grauert.Forster
