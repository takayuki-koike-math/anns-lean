module

public import Oka.CohomologyRowCoordinates

/-! The block-rank formula for homology after any additive functor to complex vector spaces. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology.Row.Block
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 165000
open scoped ENat
variable {C : Type 1} [Category.{0} C] [Abelian C]
variable {X Y : C} {S T : ShortComplex C}
variable (F : C ⥤ ModuleCat.{0} ℂ) [F.Additive]

theorem formula (v : S ⟶ T)
    [FiniteDimensional ℂ ↥(F.obj (S.X₃ ⊞ T.X₂))] [FiniteDimensional ℂ ↥(F.obj T.X₂)] :
    dimImage (F.map (matrix v)) =
      dimImage (F.map S.g) + (dimImage (ShortComplex.homologyMap (F.mapShortComplex.map v)) +
        dimImage (F.map T.f)) := by
  rw [← factor (F.mapShortComplex.map v)]
  exact rank (F.map (biprod.fst : S.X₂ ⊞ T.X₁ ⟶ S.X₂)).hom
    (F.map biprod.snd).hom (F.map (biprod.fst : S.X₃ ⊞ T.X₂ ⟶ S.X₃)).hom
    (F.map biprod.snd).hom (F.map (matrix v)).hom
    (F.map S.g).hom (F.map v.τ₂).hom (F.map T.f).hom
    (F.mapShortComplex.obj S).iCycles.hom (F.mapShortComplex.obj T).pOpcycles.hom
    (pair F) (joint F) (first F v) (second F v) (cycles (S.map F)) (opcycles (T.map F))
end Oka.Grauert.AnalyticSpace.Cohomology.Row.Block
