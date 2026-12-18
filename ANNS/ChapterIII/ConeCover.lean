module

public import ANNS.ChapterIII.ConeModel

/-! # ANNS III.2.68. The holomorphic quadratic map to the reduced cone -/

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

namespace QuadraticCone

open Atlas AnalyticGeometry AnalyticGeometry.Dimension AnalyticGeometry.Fractions
open AnalyticGeometry.LocalEquation
open QuotientCoherence (germAt)
open scoped nonZeroDivisors ENat

def Φ (w : H 2) : H 3 := ![w 0 ^ 2,w 1 ^ 2,w 0 * w 1]

theorem lands (w : H 2) : Φ w ∈ cone := (mul_pow _ _ _).symm

theorem phi_analytic (w : H 2) : AnalyticAt ℂ Φ w := by
  apply (analyticAt_pi_iff (f := fun i z ↦ Φ z i)).mpr
  intro i
  have h := Oka.Grauert.Coordinate.analytic_coord (I := Fin 2) 0 w
  have k := Oka.Grauert.Coordinate.analytic_coord (I := Fin 2) 1 w
  fin_cases i
  · exact h.pow 2
  · exact k.pow 2
  · exact h.mul k

theorem regular : Node.A.Regular A Φ :=
  fun w ↦ regular_plain.mpr (plain_iff.mpr (phi_analytic w))

theorem in_ideal {U : Opens A.object.space} (s : Sections A.object.space U) :
    s ∈ J.onOpen U ↔ ∀ y : U, y.val ∈ cone → A.object.value y s = 0 := by
  rw [J,← atlas_vanishing,vanishing_iff]

theorem kills : J.Vanishes (Atlas.morphism regular) := by
  intro U s hs
  apply ReducedFunctions.ext (example_2_31_i Node.A.manifold)
    (Components.manifold_reduced Node.A.manifold)
  intro p
  rw [map_zero]
  exact (LocRingSpC.remark_3_95 (Atlas.morphism regular) p s).trans
    ((in_ideal s).mp hs _ (lands p.val))

def coverMap : P ⟶ X := J.lift (Atlas.morphism regular) kills

theorem composite : coverMap ≫ J.inclusionMap = Atlas.morphism regular :=
  J.lift_comp _ _

abbrev π (w : H 2) : X.space := coverMap.val.base w

theorem point_pi (w : H 2) : point (π w) = Φ w :=
  J.lift_base (Atlas.morphism regular) kills w

theorem vertex_zero : π 0 = vertex := by
  apply Subtype.ext
  change point (π 0) = (0 : H 3)
  rw [point_pi]
  funext i
  fin_cases i <;> simp [Φ]

theorem symmetry (w : H 2) : π (-w) = π w := by
  apply Subtype.ext
  change point (π (-w)) = point (π w)
  rw [point_pi,point_pi]
  funext i
  fin_cases i <;> simp [Φ]

end QuadraticCone

end ANNS.ChapterIII.ComplexGeometry
