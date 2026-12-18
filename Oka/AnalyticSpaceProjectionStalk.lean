module

public import Oka.AnalyticSpaceProjectionExchange

/-! Compatibility of multiplication by a section of the direct algebra with evaluation at an arbitrary point upstairs. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan ComplexStalk StalkModule Tensor


namespace Projection
variable {W X Y Z : AnalyticSpace} {U V : Opens Y} (f : X ⟶ Y)
variable {N N' : SheafOfModules.{0} Y.R}
variable {L L' M M' P P' : SheafOfModules.{0} X.R}
variable (v : N ⟶ push f.lift.σ M)

open ProperImage

theorem multiply_germ (x : X) (h : f.base x ∈ U) (a : Sec (directStructure f) U)
    (s : G Y.scalars N (f.base x)) :
    Ringed.stalkMap f.lift.σ Y.scalars X.scalars x (𝟙 (push f.lift.σ M))
      (morph Y.scalars (f.base x) (multiply f v)
        (Tensor.stalkEquiv (directStructure f) N (f.base x)
          (pureAt (ComplexStalk.germ Y.scalars _ h a) s))) =
      act (StalkRing.germ X.R (show x ∈ pre f.base U from h) (ringUp f.lift.σ U a))
        (Ringed.stalkMap f.lift.σ Y.scalars X.scalars x v s) := by
  obtain ⟨V,i,hx,t,rfl⟩ := ComplexStalk.repr s h
  rw [← at_res Y.scalars i hx a,Tensor.stalkEquiv_pair,morph_germ,Ringed.on_germ,Ringed.on_germ]
  change ComplexStalk.germ X.scalars M _ (upstairs f.lift.σ M V (action (multiply f v) V
    (Tensor.pair (rst _ i a) t))) = _
  rw [multiply_pair]
  let hx' : x ∈ pre f.base V := hx
  have e : StalkRing.germ X.R hx' (ringUp f.lift.σ V (rst _ i a)) =
      StalkRing.germ X.R (show x ∈ pre f.base U from h) (ringUp f.lift.σ U a) :=
    StalkRing.restrict X.R (pre_le f.base i) hx' (ringUp f.lift.σ U a)
  rw [← e,act_germ]

theorem multiply_discontinuous :
    Tensor.discontinuous (multiply f v) ≫
      Ringed.discontinuous f.lift.σ Y.scalars X.scalars (𝟙 (push f.lift.σ M)) =
    multiply f (Ringed.discontinuous f.lift.σ Y.scalars X.scalars v) := by
  apply Tensor.ext
  intro U r s
  apply (upstairs f.lift.σ _ U).injective
  rw [← action_comp,multiply_pair]
  apply (Godement.sections X.scalars M _).injective
  funext x
  rw [Ringed.discontinuous_apply,Tensor.discontinuous,← action_comp,Godement.map_apply,family_pair]
  exact multiply_germ f v x.val x.property r (Godement.sections Y.scalars N U s ⟨_,x.property⟩)
@[reassoc]
theorem quotient_action :
    out N ≫ Ringed.quotient f.lift.σ Y.scalars X.scalars v =
      Ringed.discontinuous f.lift.σ Y.scalars X.scalars v ≫ (direct f.lift.σ).map (out M) :=
  Ringed.quotient_comm f.lift.σ Y.scalars X.scalars v

theorem multiply_quotient :
    Tensor.quotient (multiply f v) ≫ Ringed.quotient f.lift.σ Y.scalars X.scalars
      (𝟙 (push f.lift.σ M)) = multiply f (Ringed.quotient f.lift.σ Y.scalars X.scalars v) := by
  let _ : Epi (out N) := (Godement.row_exact Y.scalars N).epi_g
  let _ := map_epi (𝟙 (directStructure f)) (out N)
  rw [← cancel_epi (Tensor.map (𝟙 (directStructure f)) (out N)),
    Tensor.quotient_comm_assoc,quotient_action,← Category.assoc,multiply_discontinuous]
  exact (multiply_natural f _ (out N) (out M) _ (quotient_action f v)).symm
end Projection
end Oka.Grauert.AnalyticSpace
