module

public import Oka.AnalyticSpaceAnnihilatorPull

/-! Stalkwise flat base change at a single point, without any flatness assumption elsewhere. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan BaseSquare TraceChange StalkModule ComplexStalk


namespace BaseChange
variable {W X Y Z : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {M N : SheafOfModules.{0} X.R}
variable (sq : IsPullback j g f k) (h : ProperSupport f.base M) (m : Coherent X.R M)
variable (z : Z) (l : FlatAt k z) (q : ℕ)

open scoped TensorProduct

include h m l in
theorem flat_at :
    Function.Bijective (BaseSquare.baseChange (commutes sq.w) (Ringed.unit j.lift.σ M)
      X.scalars W.scalars Y.scalars Z.scalars z Y.T Z.T q) :=
  flat_pull_at f.lift g.lift k.lift (commutes sq.w) X.scalars W.scalars Y.scalars Z.scalars
    z X.atlas Y.atlas W.atlas Z.atlas h m (cartesian sq) W.coherent l (jets sq z).jets q

def stalkIso (h : ProperSupport f.base M) (m : Coherent X.R M) (z : Z)
    (l : FlatAt k z) (q : ℕ) :
    let _ := (k.stalkMap z).toAlgebra
    let _ := structureAt Y.scalars ((image f q).obj M) (k.base z)
    let _ := structureAt Z.scalars ((image g q).obj ((pull j).obj M)) z
    Z.LocalRing z ⊗[Y.LocalRing (k.base z)] G Y.scalars ((image f q).obj M) (k.base z)
      ≃ₗ[Z.LocalRing z] G Z.scalars ((image g q).obj ((pull j).obj M)) z :=
  LinearEquiv.ofBijective _ (flat_at sq h m z l q)

include sq h m l

theorem comparison_stalk :
    Function.Bijective (ComplexStalk.morph Z.scalars z (change sq q M)) := by
  let e := Ringed.stalkEquiv k.lift.σ Y.scalars Z.scalars z ((image f q).obj M) Z.T Y.T
  apply (Function.Bijective.of_comp_iff _ e.bijective).mp
  have t : ComplexStalk.morph Z.scalars z (change sq q M) ∘ e = ⇑(stalkIso sq h m z l q) :=
    funext (sheafChange_stalk (commutes sq.w) (Ringed.unit j.lift.σ M)
      X.scalars W.scalars Y.scalars Z.scalars z Y.T Z.T q)
  rw [t]
  exact (stalkIso sq h m z l q).bijective

theorem annihilator_at :
    equations ((image g q).obj ((pull j).obj M)) z =
      Ideal.map (k.stalkMap z) (equations ((image f q).obj M) (k.base z)) := by
  let _ := (k.stalkMap z).toAlgebra
  let _ := structureAt Y.scalars ((image f q).obj M) (k.base z)
  let _ := structureAt Z.scalars ((image g q).obj ((pull j).obj M)) z
  have : Module.Flat (Y.LocalRing (k.base z)) (Z.LocalRing z) := l
  have : Module.Finite (Y.LocalRing (k.base z)) (G Y.scalars ((image f q).obj M) (k.base z)) :=
    StalkModule.finite Y.scalars _ _ (on_support f h m q).1
  exact AnnihilatorBase.of_equiv (Y.LocalRing (k.base z)) (Z.LocalRing z) _
    (stalkIso sq h m z l q)
end BaseChange
end Oka.Grauert.AnalyticSpace
