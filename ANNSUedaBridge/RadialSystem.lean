module

public import ANNSUedaBridge.RadialLinear
public import ANNSUedaBridge.DirectLimitLegs
public import ANNSUedaBridge.ShrinkingDiscs

/-! # ANNS IV.1.44. The locally convex direct limit along positive radii. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
open ANNS.ChapterIII ANNS.ChapterIII.FiberExpansion ANNS.ChapterIII.FiberExpansion.Line
namespace LinearTube

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6400
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open Descent Descent.Frame OrderedCech OrderedCech.Comparison
open Set Function
open scoped Topology
attribute [local instance] OrderedCech.has_ext
open ComplexGeometry ComplexGeometry.AnalyticGeometry
open Potentials.FlatLines
open ANNS.ChapterIII.UedaEstimate.Cech
open Filter ComplexTangent HolBundle
open UedaEstimate UedaEstimate.Cech UedaEstimate.Bundle Laurent
open scoped Bundle
variable {X : TopCat.{0}} {B : ComplexGeometry.Atlas X} {V : X → Type}
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (_root_.Bundle.TotalSpace (H 1) V)]
variable (P : HolBundle.Presentation B V 1)
variable {A D : Opens ℂ} {x : X} {w : ℂ}
variable (u : P.I → Torus) {z : Total V} {a : Edges P.U Torus}
variable {i j : P.I}
open scoped ANNS.ChapterIII.SectionTopology
variable [T2Space X] [SecondCountableTopology X]
variable (h : P.IsUnitaryFlat) (r : Radial A)
variable {F G : P.I → P.I → X → ℂ → ℂ} {s : P.I → X → ℂ → ℂ}
variable (p : Represents P a)
variable {m : ℕ} (l : PlaneCover P)
open ANNS.NonnegativeCohomology ANNS.ChapterIII.Bumping
open scoped ANNS.ChapterIII.SectionTopology.Cech
attribute [local instance] Scalar.models
open Kazama
attribute [local instance] oneScalars

/-- Cohomology of the disc neighborhoods, in the order of decreasing radii.
All the arrows are the restriction maps on the derived functor. -/
def system : Sequence where
  E n := HOne P (stageDisc n)
  module' n := oneScalars P (stageDisc n)
  top n := oneTopology P (stageDisc n)
  additive' n := (one_tvs P (stageDisc n)).1
  poly n := poly P (stageDisc n)
  move _ _ l := restrict P (nested l)
  same _ x := identity P x
  chain _ _ _ a b x := trans P (nested a) (nested b) x

/-- The locally convex direct limit in Example IV.1.44. -/
abbrev Germ := (system P).Limit

def germ (n : ℕ) : HOne P (stageDisc n) →ₗ[ℂ] Germ P := (system P).leg n

theorem continuous (n : ℕ) :
    let _ := oneTopology P (stageDisc n)
    Continuous (germ P n) := (system P).continuous n

theorem generate (z : Germ P) : ∃ n,∃ x,germ P n x = z :=
  (system P).represents z

theorem move {i j : ℕ} (l : i ≤ j) (x : HOne P (stageDisc i)) :
    germ P j (restrictOne P (nested l) x) = germ P i x := (system P).leg_move l x

theorem vanishes (i : ℕ) (x : HOne P (stageDisc i)) :
    germ P i x = 0 ↔ ∃ j,∃ l : i ≤ j,restrictOne P (nested l) x = 0 :=
  (system P).leg_zero i x

end LinearTube
end
end ANNS.ChapterIV.JetTopology
