module

public import Oka.AnalyticSpaceUnitEpi
public import Oka.AnalyticSpaceSteinBase

/-! For proper morphisms epimorphy, schematic dominance, and joint injectivity at each fibre are equivalent. Proper bimorphisms are isomorphisms. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 120000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan BaseSquare TraceChange ComplexStalk StalkModule _root_.Oka.Grauert.Nullstellensatz


namespace UnitMap
variable {W X Y Z : AnalyticSpace} (f : X ⟶ Y)

theorem epi_iff_ideal (h : IsProperMap f.base) : Epi f ↔ ∀ y, ProperImage.equations f y = ⊥ :=
  (mono_iff_epi f h).symm.trans (ideal_iff_zero f)

theorem epi_iff_sections (h : IsProperMap f.base) :
    Epi f ↔ ∀ U, Function.Injective (Transfer.pull f.lift.σ U) :=
  (mono_iff_epi f h).symm.trans ⟨fun _ => sections_of_mono f,monic_of_sections f⟩

theorem epi_iff_fibres (h : IsProperMap f.base) :
    Epi f ↔ ∀ (y : Y) (r s : Y.LocalRing y),
      (∀ (x : X) (e : f.base x = y), f.atPoint x e r = f.atPoint x e s) → r = s := by
  constructor
  · intro a y r s e
    apply sub_eq_zero.mp
    have b : r - s ∈ ProperImage.equations f y :=
      (ProperImage.over f h _).mpr fun x p => by rw [map_sub,e x p,sub_self]
    rwa [(epi_iff_ideal f h).mp a y,Ideal.mem_bot] at b
  exact fun l => (epi_iff_sections f h).mpr (section_injective f l)

theorem onto (h : IsProperMap f.base) [a : Epi f] : Function.Surjective f.base := by
  intro y
  change y ∈ Set.range f.base
  apply (ProperImage.locus f h).le
  change ProperImage.equations f y ≠ ⊤
  rw [(epi_iff_ideal f h).mp a y]
  exact bot_ne_top

theorem iso_of_bimorphism (h : IsProperMap f.base) [Mono f] [Epi f] : IsIso f := by
  have := mono_of_epi f h
  have := epi_of_immersion f (closed f h)
  have := isIso_of_mono_of_epi (arrow f)
  have l : SteinProjection f := SteinProjection.iff_unit.mpr ⟨h,⟨asIso (arrow f)⟩⟩
  exact l.iso_of_injective (injective f)

theorem iso_iff_bimorphism (h : IsProperMap f.base) :
    IsIso f ↔ Mono f ∧ Epi f := by
  constructor
  · intro _
    exact ⟨inferInstance,inferInstance⟩
  rintro ⟨_,_⟩
  exact iso_of_bimorphism f h
end UnitMap
end Oka.Grauert.AnalyticSpace
