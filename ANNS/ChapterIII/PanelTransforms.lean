module

public import ANNS.ChapterIII.PanelOverlap

/-! # ANNS III.2.73. Total and strict transforms, specialized to the atlas of a chosen plane chart. -/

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

namespace Surface

open LocRingSpC Atlas PointBlowup Modification Resolution

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {M : Atlas X} {N : Atlas Y}

namespace Panel

open Principal Cartier Cartier.Pullback LocalEquation Fractions Twist Along
open ANNS.ChapterIII.VanishingOrder
open scoped ENat

variable (a : Panel M) [T2Space X] [SecondCountableTopology X]

theorem modification : Over a.down {a.origin} := point_over a.center
theorem smooth : IsComplexManifold a.up.object := a.center.manifold

theorem step {Z : Set M.object.space} (hz : a.origin ∈ Z) : Steps a.down Z 1 :=
  Steps.chart a.center hz

theorem dim : M.manifold.chart.dimension a.origin = 2 := by
  apply M.manifold.chart.dimension_iff.mpr
  have h : ModeledAt M.object a.origin (M.dim a.origin) := M.modeledAt a.origin
  rw [a.center.dimension] at h
  exact h

theorem small : Small M.object {a.origin} :=
  point_small M.manifold (by rw [a.dim];decide)

abbrev exc := exceptionalPrime a.center
abbrev totalMap := transform M.manifold a.smooth (a.modification.full a.smooth)
abbrev strictMap := strictDivisor M.manifold a.smooth a.modification
abbrev lift (P : Weil.Component M.object) := liftPrime M.manifold a.smooth a.modification a.small P

theorem single_lift (P : Weil.Component M.object) :
    a.strictMap (single P) = single (a.lift P) :=
  strict_single M.manifold a.smooth a.modification a.small _

theorem formula {t : Sections M.object.space ⊤} (ht : Regular M.object t) :
    a.totalMap (Principal.divisor M.manifold (liftUnit ht)) =
      a.strictMap (Principal.divisor M.manifold (liftUnit ht)) +
      ((pointOrder (globalGerm M.object a.origin t)).toNat : ℤ) • single a.exc := by
  have hL := global_effective ht
  have he := (reflects_point a.center).coeff a.smooth a.exc
    (show Exceptional a.down {a.origin} a.exc from subset_rfl)
    (isTotal a.modification.target a.modification.source (a.modification.full a.smooth) _) hL
  rw [order_equation hL ht rfl (show a.origin ∈ (⊤ : Opens M.object.space) from trivial)] at he
  have hs := strict_add M.manifold a.smooth a.modification a.exc rfl
    (toWeil M.manifold (Cartier.principal M.object ⊤ (liftUnit ht)))
  rw [transform_cartier] at hs
  rw [he,← transform_cartier M.manifold a.smooth] at hs
  exact hs

end Panel

end Surface

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
