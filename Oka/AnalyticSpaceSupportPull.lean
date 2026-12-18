module

public import Oka.AnalyticSpaceAnnihilatorSupport
public import Oka.AnnihilatorBaseLocal

/-! For arbitrary analytic pullback the support of a finite type module is the inverse image. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan BaseSquare TraceChange StalkModule ComplexStalk
variable {W X Y Z : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {M N : SheafOfModules.{0} X.R}

theorem not_support (M : SheafOfModules.{0} X.R) (m : M.IsFiniteType) (x : X) :
    x ∉ moduleSupport M ↔ Subsingleton (G X.scalars M x) := by
  refine ⟨Principal.off_stalk X.scalars x,fun t => ?_⟩
  apply Relative.off_of_germs m
  intro U p s
  obtain ⟨V,v,i,l⟩ := ComplexStalk.vanishes (t.elim (ComplexStalk.germ X.scalars M p s) 0)
  exact ⟨V,v,i,l⟩

theorem support_pull (j : W ⟶ X) (m : M.IsFiniteType) :
    moduleSupport ((BaseChange.pull j).obj M) = j.base ⁻¹' moduleSupport M := by
  ext w
  apply not_iff_not.mp
  rw [Set.mem_preimage,not_support _ (Ringed.back_finite j.lift.σ X.scalars W.scalars W.T X.T m),
    not_support _ m]
  let _ := (j.stalkMap w).toAlgebra
  let _ := structureAt X.scalars M (j.base w)
  let _ := structureAt W.scalars ((BaseChange.pull j).obj M) w
  have : IsLocalHom (algebraMap (X.LocalRing (j.base w)) (W.LocalRing w)) := j.local w
  have : Module.Finite (X.LocalRing (j.base w)) (G X.scalars M (j.base w)) :=
    StalkModule.finite X.scalars M (j.base w) m
  let e := Ringed.stalkEquiv j.lift.σ X.scalars W.scalars w M W.T X.T
  exact (show Subsingleton (G W.scalars ((BaseChange.pull j).obj M) w) ↔ _ from
    ⟨fun _ => e.injective.subsingleton,fun _ => e.surjective.subsingleton⟩).trans
      (AnnihilatorBase.detects_zero (X.LocalRing (j.base w)) (W.LocalRing w) _)

theorem annihilator_pull_locus (j : W ⟶ X) (m : Coherent X.R M) :
    (annihilator (BaseChange.coherent_pull j m)).locus = ((annihilator m).inverse j).locus := by
  rw [ClosedIdeal.inverse_locus,annihilator_locus,annihilator_locus,support_pull j m.1]
end Oka.Grauert.AnalyticSpace
