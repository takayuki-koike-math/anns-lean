module

public import Oka.ThickGrauert
public import Oka.SteinDual

/-! The projection over the dual numbers. Both the domain and the target carry the split square-zero extension, and the coherent module need not be flat over it. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} (g : Map A B f)


def dualPull (U : Opens Y) : Dual.Pair B U →+* Dual.Pair A (pre f U) where
  toFun x := ⟨pull g.ringMap U x.fst,pull g.ringMap U x.snd⟩
  map_zero' := TrivSqZeroExt.ext (map_zero _) (map_zero _)
  map_one' := TrivSqZeroExt.ext (map_one _) (map_zero _)
  map_add' x y := TrivSqZeroExt.ext (map_add _ _ _) (map_add _ _ _)
  map_mul' x y := by
    refine TrivSqZeroExt.ext (map_mul _ _ _) ?_
    let r := pull g.ringMap U
    change r (x.fst * y.snd + x.snd * y.fst) =
      r x.fst * r y.snd + r x.snd * r y.fst
    rw [map_add,map_mul,map_mul]

def dualLift : Layers.Lift (Dual.thickening A) (Dual.thickening B) g where
  σ := { hom := {
    app := fun V => RingCat.ofHom (dualPull g V.unop)
    naturality := by
      intro V W i
      apply ConcreteCategory.hom_ext
      intro x
      let t : Dual.Pair B V.unop := x
      exact TrivSqZeroExt.ext (pull_res g.ringMap i.unop.le t.fst).symm
        (pull_res g.ringMap i.unop.le t.snd).symm } }
  square _ _ := rfl

variable {d : ℕ} [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℂ,Fin d → ℂ) ∞ X]
variable {Z : Opens X} [T2Space X] [CompactSpace Z] [SecondCountableTopology Z]
variable {L : SheafOfModules.{0} (Dual.ring (manifold (Fin d → ℂ) Z))}

theorem compact_dual (hL : Coherent _ L) (q : ℕ) :
    Coherent (Dual.ring (manifold (Fin 0 → ℂ) Point))
      (((direct (dualLift (projection Z)).σ).rightDerived q).obj L) :=
  compact_thick (dualLift (projection Z)) hL q

theorem compact_dual_structure (Z : Opens X) [CompactSpace Z] [SecondCountableTopology Z] (q : ℕ) :
    Coherent _ (((direct (dualLift (projection (d := d) Z)).σ).rightDerived q).obj
      (SheafOfModules.unit (Dual.ring (manifold (Fin d → ℂ) Z)))) := by
  let _ := ChartedSpace.locallyCompactSpace (Fin d → ℂ) Z
  exact compact_dual (Dual.coherent _ (manifold_atlas (d := d) Z).coherent) q

end Oka.Grauert
