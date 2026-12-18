module

public import Oka.AnalyticSpaceBaseFlatEpi
public import Oka.AnnihilatorBaseFlat
public import Oka.StalkOpenEquiv

/-! The annihilator ideal of a coherent module, and its pullback by a map flat at the point. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart StalkModule ComplexStalk
variable {W X Y Z : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {M N : SheafOfModules.{0} X.R}

abbrev equations (M : SheafOfModules.{0} X.R) :=
  StalkAnnihilator.atPoint X.scalars M

def annihilator (m : Coherent X.R M) : ClosedIdeal X :=
  ⟨equations M,StalkAnnihilator.equations X.T X.scalars m⟩

theorem equations_iso (e : M ≅ N) (x : X) : equations M x = equations N x := by
  ext a
  rw [equations,equations,StalkAnnihilator.mem_iff,StalkAnnihilator.mem_iff]
  constructor
  · intro h y
    obtain ⟨t,rfl⟩ := (ofIso X.scalars x e).surjective y
    rw [← ofIso_act,h,map_zero]
  intro h y
  apply (ofIso X.scalars x e).injective
  rw [ofIso_act,h,map_zero]

theorem equations_pull (f : X ⟶ Y) {L : SheafOfModules.{0} Y.R} (m : L.IsFiniteType)
    (x : X) (l : BaseChange.FlatAt f x) :
    equations ((BaseChange.pull f).obj L) x = Ideal.map (f.stalkMap x) (equations L (f.base x)) := by
  let _ := (f.stalkMap x).toAlgebra
  let _ := structureAt Y.scalars L (f.base x)
  let _ := structureAt X.scalars ((BaseChange.pull f).obj L) x
  have : Module.Finite (Y.LocalRing (f.base x)) (G Y.scalars L (f.base x)) :=
    StalkModule.finite Y.scalars L (f.base x) m
  have : Module.Flat (Y.LocalRing (f.base x)) (X.LocalRing x) := l
  exact AnnihilatorBase.of_equiv (Y.LocalRing (f.base x)) (X.LocalRing x)
    (G Y.scalars L (f.base x)) (Ringed.stalkEquiv f.lift.σ Y.scalars X.scalars x L X.T Y.T)

theorem annihilator_pull (f : X ⟶ Y) {L : SheafOfModules.{0} Y.R} (m : Coherent Y.R L)
    (l : ∀ x, BaseChange.FlatAt f x) :
    annihilator (BaseChange.coherent_pull f m) = (annihilator m).inverse f :=
  ClosedIdeal.ext fun x => equations_pull f m.1 x (l x)
end Oka.Grauert.AnalyticSpace
