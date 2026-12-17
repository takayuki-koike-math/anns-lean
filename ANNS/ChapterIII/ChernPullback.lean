module

public import ANNS.ChapterIII.PullbackGauge
public import ANNS.ChapterII.FlatChernNatural

/-! # ANNS III.2.22. Naturality of both coefficient versions of the first Chern class -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y : TopCat.{0}}
    {n m k : ℕ}

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H 1) V)]

namespace Presentation

variable (L : Presentation A V 1)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection

open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open ExponentialSequence
attribute [local instance] OrderedCech.has_ext

open Comparison.BaseMap

variable [T2Space X] [ParacompactSpace X] [T2Space Y] [ParacompactSpace Y]
    {B : Atlas Y} {F : Y ⟶ X} (hF : B.Regular A F)

theorem c1_pull :
    (L.pullObject hF).data.c1 = pullConstant F ℤ 2 L.c1 :=
  ((ContinuousAtlas.chern_eq_iff_gauge _ _).mpr (L.pull_gauge hF)).trans
    (ContinuousAtlas.pull_chern F L.frameCocycle)

theorem realC1_pull :
    (L.pullObject hF).data.realC1 = pullConstant F ℝ 2 L.realC1 := by
  rw [realC1,L.c1_pull hF,realC1]
  exact (pullSheaf_square F (BaseMap.constant F ℤ) (BaseMap.constant F ℝ)
    (integersReal X) (integersReal Y) rfl L.c1).symm


end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
