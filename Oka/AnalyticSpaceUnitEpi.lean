module

public import Oka.AnalyticSpaceUnitInjective
public import Oka.AnalyticSpaceLinearSpace
public import Oka.AnalyticSpaceImageDominant

/-! A linear space probes the whole kernel of the structure morphism. Thus proper epimorphisms induce injections on sections over all opens. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan BaseSquare TraceChange ComplexStalk StalkModule _root_.Oka.Grauert.Nullstellensatz


namespace UnitMap
variable {W X Y Z : AnalyticSpace} (f : X ⟶ Y)

theorem cancel_form [Epi f] {M : SheafOfModules.{0} Y.R} (m : Coherent Y.R M)
    (a b : M ⟶ SheafOfModules.unit Y.R) (e : a ≫ arrow f = b ≫ arrow f) : a = b := by
  apply LinearSpace.lift_injective m (𝟙 Y)
  apply (cancel_epi f).mp
  rw [LinearSpace.lift_comp,LinearSpace.lift_comp]
  exact congrArg (LinearSpace.lift m (f ≫ 𝟙 Y)) e

theorem mono_of_epi [Epi f] (h : IsProperMap f.base) : Mono (arrow f) := by
  apply Abelian.mono_of_kernel_ι_eq_zero
  have c := kernel_coherent (arrow f) Y.coherent (ProperImage.coherent f h)
  apply cancel_form f c
  rw [kernel.condition,zero_comp]

theorem sections_of_mono [Mono (arrow f)] (U : Opens Y) :
    Function.Injective (Transfer.pull f.lift.σ U) :=
  by
    intro s t e
    apply GermFamily.germ_ext
    intro y
    apply (unitMap_bijective Y.scalars y.val).injective
    apply ComplexStalk.injective Y.scalars (arrow f)
    rw [unitMap_germ,unitMap_germ,morph_germ,morph_germ]
    exact congrArg (ComplexStalk.germ Y.scalars (ProperImage.directStructure f) y.property) e

theorem ideal_iff_zero :
    Mono (arrow f) ↔ ∀ y, ProperImage.equations f y = ⊥ := by
  constructor
  · intro a y
    apply eq_bot_iff.mpr
    intro r hr
    obtain ⟨U,_,p,s,rfl⟩ := StalkRing.repr r (show y ∈ (⊤ : Opens Y) from trivial)
    obtain ⟨V,i,q,e⟩ := ProperImage.vanishes f p s hr
    have t := sections_of_mono f V (e.trans (map_zero _).symm)
    rw [← StalkRing.restrict Y.R i q,t,map_zero]
    exact Submodule.zero_mem _
  intro e
  apply monic_of_sections
  intro U
  apply (injective_iff_map_eq_zero _).mpr
  intro s t
  apply GermFamily.germ_ext
  intro y
  have w := ProperImage.annihilates f y.property s t
  rw [e,Ideal.mem_bot] at w
  exact w.trans (map_zero _).symm

theorem mono_iff_epi (h : IsProperMap f.base) : Mono (arrow f) ↔ Epi f :=
  ⟨fun a => ProperImage.epi_of_zero f h ((ideal_iff_zero f).mp a),fun _ => mono_of_epi f h⟩
end UnitMap
end Oka.Grauert.AnalyticSpace
