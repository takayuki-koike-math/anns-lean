module

public import Oka.AnalyticSpacePasteUnit

/-! Godement resolutions and their cokernels respect composition of coefficient morphisms on successive spaces. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan BaseSquare TraceChange ComplexStalk StalkModule


namespace BaseChange
variable {W X Y Z : AnalyticSpace} (f : X ⟶ Y) (j : W ⟶ X)
variable {M : SheafOfModules.{0} Y.R} {N : SheafOfModules.{0} X.R} {L : SheafOfModules.{0} W.R}
variable (v : M ⟶ push f.lift.σ N) (w : N ⟶ push j.lift.σ L)

theorem stalk_comp (p : W) (x : G Y.scalars M (f.base (j.base p))) :
    Ringed.stalkMap (j ≫ f).lift.σ Y.scalars W.scalars p (overComp f j v w) x =
      Ringed.stalkMap j.lift.σ X.scalars W.scalars p w
        (Ringed.stalkMap f.lift.σ Y.scalars X.scalars (j.base p) v x) := by
  obtain ⟨U,_,hu,s,rfl⟩ := repr x (show f.base (j.base p) ∈ (⊤ : Opens Y) from trivial)
  rw [Ringed.on_germ,Ringed.on_germ,Ringed.on_germ]
  rfl

theorem godement_comp :
    Ringed.discontinuous (j ≫ f).lift.σ Y.scalars W.scalars (overComp f j v w) =
      overComp f j (Ringed.discontinuous f.lift.σ Y.scalars X.scalars v)
        (Ringed.discontinuous j.lift.σ X.scalars W.scalars w) := by
  ext U s
  funext p
  exact stalk_comp f j v w p.val
    (Godement.sections Y.scalars M U.unop s ⟨f.base (j.base p.val),p.property⟩)

theorem quotient_comp :
    Ringed.quotient (j ≫ f).lift.σ Y.scalars W.scalars (overComp f j v w) =
      overComp f j (Ringed.quotient f.lift.σ Y.scalars X.scalars v)
        (Ringed.quotient j.lift.σ X.scalars W.scalars w) := by
  unfold overComp
  rw [← cancel_epi (cokernel.π (Godement.insert Y.scalars M)),Ringed.quotient_comm,
    Ringed.quotient_comm_assoc,← Functor.map_comp,Ringed.quotient_comm]
  rw [godement_comp]
  unfold overComp
  rw [Functor.map_comp,Category.assoc]
  rfl
end BaseChange
end Oka.Grauert.AnalyticSpace
