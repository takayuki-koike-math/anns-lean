module

public import Oka.NullLocal
public import Oka.GenerationObstruction
public import Oka.SteinRows

/-! A finitely generated ideal of global functions on a Stein space is completely determined by its stalkwise conditions. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Nullstellensatz
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing Presentation
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y} {p : Y} {J : Type} [Fintype J]
variable (D : Thickening S B) (b : Atlas B)
variable (f : J → Coeff S ⊤) (g : Coeff S ⊤)

abbrev ideal (f : J → Coeff S ⊤) := Ideal.span (range f)

abbrev idealAt (p : Y) := generated f (show p ∈ (⊤ : Opens Y) from trivial)

theorem localize (h : g ∈ ideal f) (p : Y) : global S p g ∈ idealAt f p := by
  obtain ⟨c,rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp h
  rw [map_sum]
  exact Ideal.mem_span_range_iff_exists_fun.mpr ⟨fun j => global S p (c j),
    Finset.sum_congr rfl fun j _ => (map_mul _ _ _).symm⟩

variable [T2Space Y] [LocallyCompactSpace Y] [SigmaCompactSpace Y]
variable (H : IsStein B) (hs : Coherent S (SheafOfModules.unit S))
include D H hs
theorem global_iff :
    g ∈ ideal f ↔ ∀ p, global S p g ∈ idealAt f p := by
  refine ⟨localize f g,fun h => ?_⟩
  let w := project (M := SheafOfModules.unit S) (I := J) f
  have e : ∃ t, action w ⊤ t = g := by
    apply (Generation.by_local w D H (tuples_coherent hs) hs g).mpr
    intro p hp
    obtain ⟨V,i,hv,c,hc⟩ := (combination hp f g).mp (h p)
    exact ⟨V,i,hv,c,hc.symm⟩
  obtain ⟨t,ht⟩ := e
  change (∑ j, t j * ρ S (le_top : (⊤ : Opens Y) ≤ ⊤) (f j)) = g at ht
  simp only [Transfer.ρ_id] at ht
  exact Ideal.mem_span_range_iff_exists_fun.mpr ⟨t,ht⟩
end Oka.Grauert.Nullstellensatz
