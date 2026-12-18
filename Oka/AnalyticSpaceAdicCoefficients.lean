module

public import Oka.AnalyticSpaceBaseDetectEpi
public import Oka.AnalyticSpaceClosedPullback
public import Oka.IdealOverDescent
public import Oka.TraceIdealProduct

/-! Comparison of the coefficient cut with pullback to the actual analytic closed subspace. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan BaseSquare TraceChange ComplexStalk StalkModule IdealFamily ProperBase


namespace BaseChange
variable {W X Y Z : AnalyticSpace}
variable (F : ClosedIdeal Y) (M : SheafOfModules.{0} Y.R)

theorem maps_bot : IdealOver.Maps F.inclusion.lift.σ F.ideal (fun _ => ⊥) :=
  fun t _ h => RingHom.mem_ker.mp (F.killed t h)

theorem kills_bot : Kills Y.scalars (fun _ => ⊥) (𝟙 M) := by
  intro p y hy
  let _ := structureAt Y.scalars M p
  rw [part,Submodule.bot_smul,Submodule.mem_bot] at hy
  rw [hy,map_zero]

def cutMap : quotient Y.scalars F.ideal M ⟶
    push F.inclusion.lift.σ ((pull F.inclusion).obj M) :=
  IdealOver.descend F.inclusion.lift.σ Y.scalars F.space.scalars
    (Ringed.unit F.inclusion.lift.σ M) (maps_bot F) (𝟙 _) (kills_bot _)

theorem cut_triangle :
    proj Y.scalars F.ideal M ≫ cutMap F M = Ringed.unit F.inclusion.lift.σ M := by
  rw [cutMap,IdealOver.comm,CategoryTheory.Functor.map_id,Category.comp_id]

theorem cut_formula (z : F.space) (x : G Y.scalars M (F.inclusion.base z)) :
    stalkLinear F.inclusion z (cutMap F M)
      (morph Y.scalars (F.inclusion.base z) (proj Y.scalars F.ideal M) x) =
      unitLinear F.inclusion z M x := by
  change Ringed.stalkMap _ _ _ _ _ _ = _
  rw [← BaseSquare.after,cut_triangle]
  rfl

theorem cut_bijective (z : F.space) :
    Function.Bijective (stalkLinear F.inclusion z (cutMap F M)) := by
  let p := F.inclusion.base z
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro y hy
    obtain ⟨x,rfl⟩ := (FormalLifts.stalk_epi Y.scalars (proj Y.scalars F.ideal M)).mp
      inferInstance p y
    rw [cut_formula] at hy
    apply ((TraceIdeal.presents Y.scalars M F.finite).2 _ x).mpr
    have e := unit_kernel F.inclusion z M (F.immersion.onto z) x
    dsimp only at e
    rw [F.kernel] at e
    exact e.mp hy
  intro y
  obtain ⟨x,rfl⟩ := unit_onto F.inclusion z M (F.immersion.onto z) y
  exact ⟨_,cut_formula F M z x⟩
end BaseChange
end Oka.Grauert.AnalyticSpace
