module

public import ANNS.ChapterIII.HolomorphicWedgeSymbol
public import ANNS.ChapterIII.DolbeaultHodgeSymmetry

/-! # ANNS III.2.126. The raising operator preserves harmonic forms on compact Kähler manifolds -/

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

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection

open AnalyticGeometry AnalyticGeometry.SpaceBundle
open scoped ComplexOrder ComplexConjugate Matrix
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
set_option maxHeartbeats 2080000

namespace Hodge
open MeasureTheory HodgeVolume
variable {P} {b : A.Pure n} (g : Fundamental.Metric b) (h : P.Metric)
    (u : P.IsUnitaryFlat)


namespace DeRham
variable {l a d : ℕ}
set_option synthInstance.maxHeartbeats 240000

open Bidegree.FiberHodge
include h in
theorem wedge_anti (hg : g.Kahler) (v : P.MixedForm ⊤) :
    anti P ⊤ (wedgeE g P ⊤ v) = wedgeE g P ⊤ (anti P ⊤ v) := by
  apply normal_test g h hg
  intro a h0 hn i
  exact normal_raise h0 hn .anti (v.val a i)

variable [T2Space X] [CompactSpace X]

theorem wedge_harmonic (hg : g.Kahler) {v : P.MixedForm ⊤} (hv : box g u.metric ⊤ v = 0) :
    box g u.metric ⊤ (wedgeE g P ⊤ v) = 0 := by
  obtain ⟨ha,hd,hh,_⟩ := killed_by_all g u hg hv
  apply (anti_kernel g u.metric _).mpr
  constructor
  · rw [wedge_anti g u.metric hg,ha,map_zero]
  · have e := DFunLike.congr_fun (raise_hol g u.metric hg ⊤) v
    change antiDag g u.metric ⊤ (wedgeE g P ⊤ v) -
      wedgeE g P ⊤ (antiDag g u.metric ⊤ v) = Complex.I • hol u.metric ⊤ v at e
    rwa [hd,map_zero,sub_zero,hh,smul_zero] at e

end DeRham

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
