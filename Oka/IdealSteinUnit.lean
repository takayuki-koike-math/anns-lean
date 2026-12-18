module

public import Oka.IdealSteinGlobal

/-! The ideal subsheaf of the structure sheaf has precisely the chosen stalks, and its sections are the functions satisfying the germ conditions. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.IdealFamily
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule Stein.Thickening LocalRank _root_.Oka.Grauert.Uniformity JetInterpolation RegularSequence Parameter Adic ComplexStalk SiteSections _root_.Oka.Grauert.Nullstellensatz
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {M N : SheafOfModules.{0} S} {E : Set Y} {p y : Y} {U V W : Opens Y}
variable {I J : Type}
variable {P Q : Ideals S}

abbrev asPart (P : Ideals S) (y : Y) : Part c (SheafOfModules.unit S) y :=
  let _ := structureAt c (SheafOfModules.unit S) y
  Submodule.map (unitEquiv c y).toLinearMap (P y)

theorem mem_part (x : stalk S p) :
    unitEquiv c p x ∈ asPart c P p ↔ x ∈ P p := by
  let _ := structureAt c (SheafOfModules.unit S) p
  refine ⟨?_,fun h => ⟨x,h,rfl⟩⟩
  rintro ⟨z,hz,e⟩
  exact (unitEquiv c p).injective e ▸ hz

theorem Local.prescription (h : Local P) : FinitelyGenerated c (asPart c P) := by
  intro p
  obtain ⟨U,hp,I,fI,s,k⟩ := h p
  refine ⟨U,hp,I,fI,AnalyticSets.asSections s,fun y hy => ?_⟩
  let _ := structureAt c (SheafOfModules.unit S) y
  rw [asPart,k y hy]
  exact AnalyticSets.unit_span c s hy

abbrev idealSheaf (P : Ideals S) := condition c (asPart c P)

theorem values (P : Ideals S) :
    Saturation.values (idealSheaf c P) = sections P := by
  ext s
  rw [mem_sections]
  change (∀ (y : Y) (_ : y ∈ (⊤ : Opens Y)),
    atPoint c (SheafOfModules.unit S) y s ∈ asPart c P y) ↔ _
  refine ⟨fun h y => ?_,fun h y _ => ?_⟩
  · exact (mem_part c _).mp (by rw [unitEquiv_global]; exact h y trivial)
  · rw [← unitEquiv_global]
    exact (mem_part c _).mpr (h y)
end Oka.Grauert.IdealFamily
