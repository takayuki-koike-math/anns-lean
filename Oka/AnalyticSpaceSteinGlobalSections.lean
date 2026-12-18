module

public import Oka.AnalyticSpaceSteinFullyFaithful

/-! Invertibility on global sections of the adjunction units for coherent modules is enough to recognize universal Stein projections, even for a non-Stein base. -/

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

open BaseChange ProperImage

theorem global_unit_finite {j : W ⟶ X} {g : W ⟶ Z} {k : Z ⟶ Y}
    (sq : IsPullback j g f k) (p : IsProperMap k.base) (e : FiniteOver k.base)
    (a : Function.Bijective (action (Ringed.unit f.lift.σ (directStructure k)) ⊤)) :
    Function.Bijective (Transfer.pull g.lift.σ ⊤) := by
  have l := finite_structure_iso sq p e
  have u : Function.Bijective (action (Ringed.unit f.lift.σ (directStructure k) ≫
      (direct f.lift.σ).map (structureArrow sq.flip)) ⊤) :=
    ((SplitExtension.module_iso_iff ((direct f.lift.σ).map (structureArrow sq.flip))).mp
      inferInstance ⊤).comp a
  rw [structure_triangle] at u
  have b : IsIso (BaseSquare.forward (commutes sq.flip.w) (functions W)) :=
    (BaseSquare.exchange (commutes sq.flip.w) (functions W)).isIso_hom
  exact (Function.Bijective.of_comp_iff' ((SplitExtension.module_iso_iff _).mp b ⊤)
    (action ((direct k.lift.σ).map (Evaluated.unitMap g.lift.σ)) ⊤)).mp u

theorem singleton_of_global [Subsingleton Y] (h : IsProperMap f.base)
    (a : Function.Bijective (Transfer.pull f.lift.σ ⊤)) : SteinProjection f := by
  refine ⟨h,(Evaluated.iso_iff _).mpr fun V => ?_⟩
  by_cases e : Nonempty V
  · obtain ⟨z⟩ := e
    have l : V = ⊤ := top_unique fun y _ => (Subsingleton.elim z.val y) ▸ z.property
    exact l.symm ▸ a
  exact ⟨fun _ _ _ => GermFamily.germ_ext fun x => (e ⟨x⟩).elim,
    fun _ => ⟨0,GermFamily.germ_ext fun x => (e ⟨⟨f.base x.val,x.property⟩⟩).elim⟩⟩

include h in
theorem universal_iff_global :
    Universal f ↔ ∀ {M : SheafOfModules.{0} Y.R}, Coherent Y.R M →
      Function.Bijective (action (Ringed.unit f.lift.σ M) ⊤) := by
  refine ⟨fun a _ m => (SplitExtension.module_iso_iff _).mp (a.unit m) ⊤,fun a => ?_⟩
  apply (infinitesimal_iff h).mpr
  intro D d i
  have p := proper_from_singleton i
  have e := UnitMap.finite_of_injective i p (fun _ _ _ => Subsingleton.elim _ _)
  exact singleton_of_global (pullback_proper f i h)
    (global_unit_finite (FibreProduct.canonical f i) p e (a (ProperImage.coherent i p)))
end SteinProjection
end Oka.Grauert.AnalyticSpace
