module

public import ANNS.ChapterIII.CurveGenusIndex

/-! # ANNS Exercise III.2 and (220). Riemann–Roch and the degree of the canonical bundle, (219)–(220) -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.ChapterII.SheafModules
open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open Descent
variable {R : LocRingSpC}

open HolBundle HolBundle.Presentation HolBundle.Presentation.Hodge
open ANNS.NonnegativeCohomology
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {A : ComplexGeometry.Atlas X} (b : A.Pure 1)

open ANNS.AlgebraicTopology
open scoped ContinuousMap
variable [SecondCountableTopology X] [ConnectedSpace X]

theorem degree_eq (L : Picard.Classes A.object) :
    algebraicDegree b L = index A.object L - index A.object 0 := rfl

theorem riemann_roch (L : Picard.Classes A.object) :
    (hZero A.object L : ℤ) - hZero A.object (canonicalClass b - L) =
      algebraicDegree b L + 1 - genus A := by
  rw [← index_rr b,degree_eq,index_trivial b]
  omega

theorem canonical_degree : algebraicDegree b (canonicalClass b) = 2 * (genus A : ℤ) - 2 := by
  have he := symmetry b 0
  rw [sub_zero] at he
  rw [degree_eq,he,index_trivial b]
  omega

variable {g : ℕ} (e : X ≃ₕ Cell.Surface.Model g)
include e

theorem formula_219 : algebraicDegree b (canonicalClass b) = 2 * (g : ℤ) - 2 := by
  rw [canonical_degree,genus_eq b e]

theorem formula_220 (L : Picard.Classes A.object) :
    (hZero A.object L : ℤ) - hZero A.object (canonicalClass b - L) =
      algebraicDegree b L + 1 - g := by
  rw [riemann_roch b,genus_eq b e]

theorem exercise_III_2_iv {M : Mod A.object} (m : Modules.Invertible M) :
    (Module.finrank ℂ (Serre.Group A M 0) : ℤ) -
      Module.finrank ℂ (Serre.Group A (Serre.twist b M) 0) =
      algebraicDegree b (lineClass M m) + 1 - g := by
  rw [← formula_220 b e,← twist_class b m,hZero_group,hZero_group]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex