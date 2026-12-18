module

public import ANNS.ChapterIII.ProjectivePointChart

/-! # ANNS III.2.66. The chart coordinate has a prime germ at [0:1] and is a unit elsewhere -/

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
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace PointOnLine

open ANNS.Projective ProjectiveAtlas ProjectiveMetric ProjectiveMetric.Annuli
open LocalEquation Fractions Principal Along
open scoped LinearAlgebra.Projectivization nonZeroDivisors

set_option maxRecDepth 4096

abbrev z := coordinate 1
abbrev localZ : LocalRing base p := germAt base hp z

theorem chart_germ :
    LocalCoordinates.localMap (param 1) (0 : ℂ) localZ = Atlas.DoublePoint.coordGerm := by
  have e := ClosedChart.germ_pull (param 1) (U := chart 1) (affine_mem 1) z (0 : ℂ)
  rw [coordinate_pull] at e
  exact e.symm

theorem prime_z : Prime localZ := by
  obtain ⟨_,hdom,hufd⟩ := (corollary_2_5 manifold).2 p
  let m := LocalCoordinates.localMap (param 1) (0 : ℂ)
  have h : Prime (m localZ) := by
    rw [show m localZ = _ from chart_germ]
    exact Cartier.Twist.Multiplicity.primeZ
  apply irreducible_iff_prime.mp
  refine ⟨fun e ↦ h.not_isUnit (e.map m),?_⟩
  intro a b he
  let := ((corollary_2_5 Atlas.line.manifold).2 (0 : ℂ)).2.1
  let : IsLocalHom m := inferInstanceAs (IsLocalHom (LocalCoordinates.localMap (param 1) (0 : ℂ)))
  have hm := h.irreducible.isUnit_or_isUnit ((congrArg m he).trans (map_mul m a b))
  exact hm.imp (isUnit_map_iff m a).mp (isUnit_map_iff m b).mp

theorem zero_iff (x : chart 1) : coord 1 x.val = 0 ↔ x.val = p := by
  constructor
  · intro e
    exact (affine_coord x.property).symm.trans ((congrArg (affinePoint 1) e).trans (affine_zero _))
  intro e
  rw [e]
  exact coord_affine 1 0

theorem unit_iff (x : chart 1) :
    IsUnit (germAt base x.property z) ↔ x.val ≠ p := by
  rw [← not_iff_not,not_not]
  exact (base.value_eq_zero x z).symm.trans ((congrArg (· = 0) (coordinate_value 1 x)).to_iff.trans
    (zero_iff x))

theorem reg_z : Regular base z := by
  apply (regular_iff manifold).mpr
  rintro ⟨x,hx⟩
  by_cases e : x = p
  · subst x
    exact prime_z.ne_zero
  exact ((unit_iff ⟨x,hx⟩).mpr e).ne_zero

end PointOnLine

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
