module

public import ANNS.ChapterIII.BlowupPoints
public import ANNS.ChapterIII.ChartDerivatives
public import ANNS.ChapterIII.ProjectiveLinear

/-! # ANNS III.2.15. The differential and cocycle of a change of centered coordinates. -/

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

open Atlas
open scoped LinearAlgebra.Projectivization

namespace PointBlowup

variable {A : Atlas X} {p : X}

namespace Center

variable (c : Center A p n)

open Tautological

variable (d a : Center A p n)

abbrev chart : Chart X := ⟨n+1,c.e⟩

def transition := d.e ∘ c.e.symm

theorem change_regular : Chart.RegularAt c.chart d.chart id p :=
  (coordinates c.admitted d.admitted c.mem d.mem).mp (identity A p)

theorem transition_zero : c.transition d 0 = 0 := by
  rw [transition,Function.comp_apply,c.origin,d.zero]

theorem analytic : AnalyticAt ℂ (c.transition d) 0 := by
  rw [← c.zero]
  exact (c.change_regular d).2

def tangent : H (n+1) ≃L[ℂ] H (n+1) := LinearEquiv.toContinuousLinearEquiv {
  toLinearMap := (c.chart.deriv d.chart id p).toLinearMap
  invFun := d.chart.deriv c.chart id p
  left_inv := Chart.deriv_left_inverse (c.change_regular d) (d.change_regular c)
    c.mem d.mem (EventuallyEq.refl _ _)
  right_inv := Chart.deriv_left_inverse (d.change_regular c) (c.change_regular d)
    d.mem c.mem (EventuallyEq.refl _ _) }

theorem tangent_eq : (c.tangent d).toContinuousLinearMap = fderiv ℂ (c.transition d) 0 := by
  rw [← c.zero]
  rfl

theorem tangent_self (v : H (n+1)) : c.tangent c v = v :=
  DFunLike.congr_fun (Chart.deriv_id (a := c.chart) c.mem) v

theorem tangent_comp (v : H (n+1)) :
    c.tangent a v = d.tangent a (c.tangent d v) :=
  DFunLike.congr_fun (Chart.deriv_comp (c := a.chart) (G := id) (d.change_regular a) (c.change_regular d) c.mem d.mem) v

def projective : (ProjectiveAtlas.standard n).Biholo (ProjectiveAtlas.standard n) :=
  ProjectiveAtlas.change (basis n) (basis n) (c.tangent d)

end Center

end PointBlowup

end ANNS.ChapterIII.ComplexGeometry
