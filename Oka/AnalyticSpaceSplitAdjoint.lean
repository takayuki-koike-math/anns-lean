module

public import Oka.AnalyticSpaceSplitLift
public import Oka.SplitExtensionTestGenerators
public import Oka.RingedBackCoherent

/-! Extension of scalars preserves the vanishing of products of images of local sections. -/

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

theorem back_coherent (n : Coherent Y.R N) (f : X ⟶ Y) :
    Coherent X.R ((Ringed.back f.lift.σ).obj N) :=
  Ringed.back_coherent f.lift.σ Y.scalars X.scalars X.T Y.T n X.coherent

def along (n : Coherent Y.R N) (f : X ⟶ Y) : space (back_coherent n f) ⟶ space n :=
  map _ n f (Ringed.unit f.lift.σ N)

theorem along_proj : along n f ≫ proj n = proj (back_coherent n f) ≫ f :=
  map_proj _ n f _

variable (v : N ⟶ push (g ≫ f).lift.σ (SheafOfModules.unit W.R))

abbrev extend :=
  Ringed.adjoint (N := push g.lift.σ (SheafOfModules.unit W.R)) f.lift.σ v

theorem extend_apply (s : Sec N U) :
    component g.lift (extend f g v) (pre f.base U)
      (upstairs f.lift.σ _ U (action (Ringed.unit f.lift.σ N) U s)) =
    component (g ≫ f).lift v U s :=
  congrArg (fun k : N ⟶ push f.lift.σ (push g.lift.σ (SheafOfModules.unit W.R)) =>
    action k U s) (Ringed.triangle (N := push g.lift.σ (SheafOfModules.unit W.R)) f.lift.σ v)

include n in
theorem extend_vanishes (h : Vanishes (g ≫ f).lift v) :
    Vanishes g.lift (extend f g v) := by
  apply vanishes_of_generators
  intro x
  obtain ⟨V,hv,I,fi,s,e⟩ := generating n.1 (f.base x)
  let t := Ringed.unit f.lift.σ N
  refine ⟨pre f.base V,hv,I,fi,Ringed.columnsOver f.lift.σ t s,
    Ringed.generates_over f.lift.σ Y.scalars X.scalars t X.T Y.T e (fun y _ =>
      (Ringed.unit_tensor f.lift.σ Y.scalars X.scalars y N X.T Y.T).2),?_⟩
  intro i j
  unfold Ringed.columnsOver t
  rw [extend_apply,extend_apply,h]
end Split
end Oka.Grauert.AnalyticSpace
