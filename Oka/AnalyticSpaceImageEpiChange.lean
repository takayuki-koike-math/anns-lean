module

public import Oka.AnalyticSpaceUnitDominant
public import Oka.AnalyticSpaceImageFiniteTests

/-! Base change of a proper epimorphism stays epic exactly when its proper image commutes with that change. In particular flat base changes preserve it. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart


namespace ProperImage
variable {W X Y Z : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable (sq : IsPullback j g f k)
variable (h : IsProperMap f.base)

theorem comparison_eq :
    IsIso (comparison sq h) ↔
      ∀ z, equations g z = Ideal.map (k.stalkMap z) (equations f (k.base z)) := by
  rw [comparison_iso_iff,square_iff]
  exact ⟨fun a z => congrArg (fun F : ClosedIdeal Z => F.ideal z) a,fun a => ClosedIdeal.ext a⟩

theorem epi_iff_comparison [a : Epi f] :
    Epi g ↔ IsIso (comparison sq h) := by
  rw [UnitMap.epi_iff_ideal g (BaseChange.proper sq h),comparison_eq]
  simp only [(UnitMap.epi_iff_ideal f h).mp a, Ideal.map_bot]

include sq h in
theorem epi_of_flat [Epi f] (l : ∀ z, BaseChange.FlatAt k z) : Epi g :=
  (epi_iff_comparison sq h).mpr (comparison_flat sq h l)

include sq in
theorem descend_epi [Epi k] [Epi g] : Epi f := by
  have t : Epi (j ≫ f) := by rw [sq.w]; infer_instance
  exact epi_of_epi j f

include sq h

theorem epi_iff_flat [Epi k] (l : ∀ z, BaseChange.FlatAt k z) :
    Epi g ↔ Epi f := by
  exact ⟨fun _ => descend_epi sq,fun _ => epi_of_flat sq h l⟩

theorem epi_after_closed_iff [a : Epi f] (l : ClosedImmersion k) :
    Epi g ↔ ∀ z, contraction f (k.base z) (RingHom.ker (k.stalkMap z)) =
      RingHom.ker (k.stalkMap z) := by
  rw [epi_iff_comparison sq h,closed_iff sq h l]
  simp only [(UnitMap.epi_iff_ideal f h).mp a,bot_sup_eq]
end ProperImage
end Oka.Grauert.AnalyticSpace
