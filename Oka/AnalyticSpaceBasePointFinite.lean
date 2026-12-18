module

public import Oka.AnalyticSpaceBasePointSource
public import Oka.ResidueGenerators

/-! A finite type module over the reduced point has a finite dimensional complex stalk. All module morphism tests reduce to one stalk. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan BaseSquare TraceChange ComplexStalk StalkModule


namespace BaseChange


theorem point_finite (P : SheafOfModules.{0} pt.R) (m : P.IsFiniteType) (p : pt) :
    FiniteDimensional ℂ (G pt.scalars P p) := by
  let _ := LocalRank.finite pt.T pt.scalars P p pt.atlas
    (RingHom.ext (reduce_constant pt)) m
  apply Module.Finite.of_injective (LocalRank.project pt.T pt.scalars P p)
  rw [injective_iff_map_eq_zero]
  intro x e
  let _ := ring pt.T p
  let _ := structureAt pt.scalars P p
  have a := (LocalRank.project_zero pt.T pt.scalars P p x).mp e
  have b : maximal pt.T p = ⊥ :=
    (IdealFamily.along_point p pt.T).symm.trans (point_ideal_zero p p)
  rwa [b,Submodule.bot_smul,Submodule.mem_bot] at a

variable {P Q : SheafOfModules.{0} pt.R}
theorem point_monic (v : P ⟶ Q) (p : pt) :
    Mono v ↔ Function.Injective (morph pt.scalars p v) :=
  (monic pt.scalars v).trans
    ⟨fun h => h p,fun h z => Subsingleton.elim p z ▸ h⟩

theorem point_epic (v : P ⟶ Q) (p : pt) :
    Epi v ↔ Function.Surjective (morph pt.scalars p v) := by
  constructor
  · intro i
    exact ComplexStalk.onto pt.scalars p v
  intro a
  apply (FormalLifts.stalk_epi pt.scalars v).mpr
  exact fun z => Subsingleton.elim p z ▸ a
end BaseChange
end Oka.Grauert.AnalyticSpace
