module

public import Oka.AnalyticSpaceSteinInfinitesimal
public import Oka.AnalyticSpacePureFaithful
public import Oka.AnalyticSpaceSplitStein

/-! On proper analytic morphisms, universal Stein projection is equivalent to invertibility of the adjunction unit on coherent modules. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan


namespace SteinProjection
variable {W X Y Z : AnalyticSpace} {f : X ⟶ Y}
variable {M N : SheafOfModules.{0} Y.R} (h : IsProperMap f.base)

open BaseChange

theorem Universal.unit (a : Universal f) (m : Coherent Y.R M) :
    IsIso (Ringed.unit f.lift.σ M) :=
  ((Split.stein_iff (Split.back_coherent m f) m f (Ringed.unit f.lift.σ M)).mp
    (a.base (Split.cartesian m f).flip)).2

include h

theorem of_finite_units
    (a : ∀ (D : AnalyticSpace) (_ : Subsingleton D) (i : D ⟶ Y),
      IsIso (Ringed.unit f.lift.σ (ProperImage.directStructure i))) : Universal f := by
  apply (infinitesimal_iff h).mpr
  intro D d i
  have u := proper_from_singleton i
  have e := UnitMap.finite_of_injective i u (fun _ _ _ => Subsingleton.elim _ _)
  exact (unit_iff (pullback_proper f i h)).mp
    ((finite_unit_iso (FibreProduct.canonical f i) u e).mp (a D d i))

theorem universal_iff_unit :
    Universal f ↔ ∀ {M : SheafOfModules.{0} Y.R}, Coherent Y.R M →
      IsIso (Ringed.unit f.lift.σ M) :=
  ⟨fun a _ m => a.unit m,fun a => of_finite_units h fun _ _ i =>
    a (ProperImage.coherent i (proper_from_singleton i))⟩

theorem universal_iff_split :
    Universal f ↔ ∀ {M : SheafOfModules.{0} Y.R} (m : Coherent Y.R M),
      SteinProjection (Split.along m f) :=
  ⟨fun a _ m => a.base (Split.cartesian m f).flip,
    fun a => (universal_iff_unit h).mpr fun {_} m =>
      ((Split.stein_iff (Split.back_coherent m f) m f (Ringed.unit f.lift.σ _)).mp (a m)).2⟩
end SteinProjection
end Oka.Grauert.AnalyticSpace
