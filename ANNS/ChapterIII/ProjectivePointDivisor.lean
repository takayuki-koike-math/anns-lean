module

public import ANNS.ChapterIII.ProjectiveSimpleZero
public import ANNS.ChapterIII.DivisorGlobalIdeal

/-! # ANNS III.2.66. The Cartier equations z and 1 on the two standard affine charts -/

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

def germ (x : base.space) : LocalRing base x :=
  if h : x ∈ chart 1 then germAt base h z else 1

theorem germ_z (x : chart 1) : germ x.val = germAt base x.property z :=
  dite_eq_left x.property

theorem at_p : germ p = localZ := germ_z ⟨p,hp⟩

theorem unit_off {x : base.space} (hx : x ≠ p) : IsUnit (germ x) := by
  unfold germ
  split
  · rename_i h
    exact (unit_iff ⟨x,h⟩).mpr hx
  exact isUnit_one

theorem off_chart (x : chart 0) :
    Associated (germ x.val) (germAt base x.property 1) := by
  rw [map_one,associated_one_iff_isUnit]
  exact unit_off (in_chart.mp x.property)

def family : Family base where
  germ := germ
  local_eq x := by
    by_cases h : x = p
    · subst x
      exact ⟨chart 1,hp,z,fun y ↦ by rw [germ_z]⟩
    exact ⟨chart 0,in_chart.mpr h,1,off_chart⟩

theorem regular : Cartier.RegularFamily family := by
  intro x
  by_cases h : x = p
  · subst x
    change germ p ∈ _
    rw [at_p]
    exact reg_z ⟨p,hp⟩
  exact (unit_off h).mem_nonZeroDivisors

def divisorP : Cartier.Divisor base := Cartier.ofFamily regular

theorem effective : Cartier.Effective divisorP := Cartier.effective_family regular

theorem at_finite : Cartier.Defines divisorP (liftUnit reg_z) := by
  apply Cartier.defines_iff.mpr
  intro x
  change Cartier.cl _ (atUnit base x (liftUnit reg_z)) = Cartier.positive (regular x.val)
  rw [at_lift]
  apply (Cartier.same_positive _ _).mpr
  change Associated _ (germ x.val)
  rw [germ_z]

theorem at_infinity : Cartier.Defines divisorP (1 : (M base (chart 0))ˣ) := by
  apply Cartier.defines_iff.mpr
  intro x
  rw [map_one]
  change 1 = Cartier.cl _ (unitOf (regular x.val))
  exact (Cartier.trivial_iff.mpr (by
    obtain ⟨u,hu⟩ := unit_off (in_chart.mp x.property)
    exact ⟨u,Units.ext (congrArg (embed _) hu)⟩)).symm

end PointOnLine

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
