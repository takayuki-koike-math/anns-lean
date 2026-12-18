module

public import Oka.AnalyticSpaceSplitAdjoint

/-! Restriction along the unit of pullback agrees with postcomposition into the original split extension. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart SplitExtension Stein.Thickening


namespace Split
variable {W X Y Z : AnalyticSpace}
variable {M M' : SheafOfModules.{0} X.R} {N N' : SheafOfModules.{0} Y.R}
variable (m : Coherent X.R M) (m' : Coherent X.R M') (n : Coherent Y.R N) (n' : Coherent Y.R N')
variable (f : X ⟶ Y) (g : W ⟶ X) {U : Opens Y}

variable (b : (Ringed.back f.lift.σ).obj N ⟶ push g.lift.σ (SheafOfModules.unit W.R))
variable (z : Vanishes g.lift b)

abbrev contract : N ⟶ push (g ≫ f).lift.σ (SheafOfModules.unit W.R) :=
  Ringed.unit f.lift.σ N ≫ (direct f.lift.σ).map b

include z in
theorem contract_vanishes : Vanishes (g ≫ f).lift (contract f g b) :=
  fun V s t => z (pre f.base V) (action (Ringed.unit f.lift.σ N) V s)
    (action (Ringed.unit f.lift.σ N) V t)

theorem lift_along :
    lift (back_coherent n f) g b z ≫ along n f =
      lift n (g ≫ f) (contract f g b) (contract_vanishes f g b z) := by
  refine Hom.section_ext (fun _ => rfl) ?_
  intro V i s
  exact (ρ_id (pull (lift n (g ≫ f) (contract f g b)
    (contract_vanishes f g b z)).lift.σ V s)).symm

theorem lift_congr {v w : N ⟶ push f.lift.σ (SheafOfModules.unit X.R)}
    {h : Vanishes f.lift v} {i : Vanishes f.lift w} (e : v = w) :
    lift n f v h = lift n f w i := by
  subst w
  rfl

theorem lift_extended (v : N ⟶ push (g ≫ f).lift.σ (SheafOfModules.unit W.R))
    (h : Vanishes (g ≫ f).lift v) :
    lift (back_coherent n f) g (extend f g v) (extend_vanishes n f g v h) ≫ along n f =
      lift n (g ≫ f) v h := by
  rw [lift_along]
  have e : contract f g (extend f g v) = v :=
    Ringed.triangle (N := push g.lift.σ (SheafOfModules.unit W.R)) f.lift.σ v
  exact lift_congr n (g ≫ f) e
end Split
end Oka.Grauert.AnalyticSpace
