module

public import ANNS.ChapterIII.BlowupOver

/-! # ANNS III.2.15. The projectivized tangent space, also in variable dimension. -/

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

variable (d : Center A p n)

/-- The tangent fiber in the atlas chart at p. The differential is an
isomorphism onto the tangent coordinates in any centered chart. -/
def differential (b : Chart X) (hb : A.Admits b) (hp : p ∈ b.e.source) :
    H b.dim ≃L[ℂ] H (n+1) :=
  let h := (coordinates hb c.admitted hp c.mem).mp (identity A p)
  let k := (coordinates c.admitted hb c.mem hp).mp (identity A p)
  LinearEquiv.toContinuousLinearEquiv {
    toLinearMap := (b.deriv c.chart id p).toLinearMap
    invFun := c.chart.deriv b id p
    left_inv := Chart.deriv_left_inverse h k hp c.mem (EventuallyEq.refl _ _)
    right_inv := Chart.deriv_left_inverse k h c.mem hp (EventuallyEq.refl _ _) }

theorem differential_comp (b : Chart X) (hb : A.Admits b) (hp : p ∈ b.e.source) (v : H b.dim) :
    c.tangent d (c.differential b hb hp v) = d.differential b hb hp v := by
  have h : Chart.RegularAt b c.chart id p :=
    (coordinates hb c.admitted hp c.mem).mp (identity A p)
  exact DFunLike.congr_fun (Chart.deriv_comp (G := id) (c := d.chart)
    (c.change_regular d) h hp c.mem).symm v

variable [T1Space X]

def tangentIso (b : Chart X) (hb : A.Admits b) (hp : p ∈ b.e.source)
    (r : H b.dim ≃L[ℂ] H (n+1)) :
    (ProjectiveAtlas.atlas r).Biholo c.hypersurface.atlas :=
  (ProjectiveAtlas.change r (basis n) (c.differential b hb hp)).trans c.exceptionalIso

theorem tangent_natural (b : Chart X) (hb : A.Admits b) (hp : p ∈ b.e.source)
    (r : H b.dim ≃L[ℂ] H (n+1)) (l : ℙ ℂ (H b.dim)) :
    (c.compare d).e ((c.tangentIso b hb hp r).e l).val =
      ((d.tangentIso b hb hp r).e l).val := by
  induction l using Projectivization.ind with
  | h v hv =>
    apply congrArg d.exceptional
    apply congrArg (Projectivization.mk' ℂ)
    exact Subtype.ext (c.differential_comp d b hb hp v)

def projectivized :
    (ProjectiveAtlas.atlas (c.differential (A.chart p) (A.admits_chart p) (A.mem p))).Biholo
      c.hypersurface.atlas :=
  c.tangentIso (A.chart p) (A.admits_chart p) (A.mem p)
    (c.differential (A.chart p) (A.admits_chart p) (A.mem p))

end Center

end PointBlowup

end ANNS.ChapterIII.ComplexGeometry
