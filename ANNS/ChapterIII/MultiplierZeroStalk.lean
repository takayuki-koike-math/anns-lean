module

public import ANNS.ChapterIII.MultiplierPolar

/-! # ANNS III.2.133. The zero ideal on a polar component -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Filter Set MeasureTheory
open WeightedIntegral
open scoped Topology Classical ENNReal

namespace Multiplier
variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} {φ ψ : X → EReal} {f g : X → ℂ} {x : X} {U V : Opens X}

open Atlas
variable [μ.IsOpenPosMeasure]

theorem polar_stalk (A : Atlas X) (hφ : Admissible μ φ) (he : ∀ᶠ y in 𝓝 x, φ y = ⊥) :
    (ideal A hφ).atPoint x = ⊥ := by
  apply eq_bot_iff.mpr
  intro z hz
  obtain ⟨D,hx,s,hs,rfl⟩ := ((ideal A hφ).mem_atPoint _).mp hz
  let U : Opens X := D
  let f : A.Ring U := s
  have h : Near μ φ (Atlas.extend f) x := hs x hx
  have hc : ∀ᶠ y in 𝓝 x, ContinuousAt (Atlas.extend f) y := by
    filter_upwards [U.isOpen.mem_nhds (show x ∈ U from hx)] with y hy
    exact (extend_good f hy).continuousAt
  obtain ⟨T,ht,ho,hy⟩ := mem_nhds_iff.mp
    ((zero_germ h he hc).and (U.isOpen.mem_nhds (show x ∈ U from hx)))
  let V : Opens X := ⟨T,ho⟩
  let i : V ⟶ U := homOfLE (show V ≤ U from fun _ hv ↦ (ht hv).2)
  have hz : A.object.space.presheaf.map i.op s = 0 := by
    change (show A.Ring V from _) = (0 : A.Ring V)
    apply Subtype.ext
    funext y
    exact (extend_at f (ht y.property).2).symm.trans (ht y.property).1
  rw [Ideal.mem_bot,← A.object.space.presheaf.germ_res_apply i x hy s,hz]
  exact map_zero (A.object.space.presheaf.germ V x hy).hom

end Multiplier

end ANNS.ChapterIII.ComplexGeometry
