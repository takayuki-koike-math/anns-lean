module

public import ANNS.ChapterIII.NadelNearChart
public import ANNS.ChapterIII.MultiplierSheaf
public import ANNS.ChapterIII.OpenVanishingIdeal

/-! # ANNS III.2.134. Compare the actual stalk ideals under pullback by a chart -/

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


variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {φ : X → EReal} {f : X → ℂ} {x : X} {μ : Measure X}

open Atlas ComplexTangent HodgeVolume
variable {A : Atlas X} {B : Atlas Y} {k n : ℕ}

open LocRingSpC LocalCoordinates
variable {ν : Measure Y} {ψ : Y → EReal}
    {F : Y → X} (hF : B.Regular A F)
    (hφ : Admissible μ φ) (hψ : Admissible ν ψ)
    (he : ∀ y : Y,∀ f : X → ℂ,Near ν ψ (f ∘ F) y ↔ Near μ φ f (F y))

omit [MeasurableSpace X] [BorelSpace X] in
theorem mapped_germ (y : Y) {U : Opens X} (hx : F y ∈ U) (s : A.Ring U) :
    localMap (Atlas.morphism hF) y (A.object.space.presheaf.germ U (F y) hx s) ∈
      (ideal B hψ).atPoint y ↔ Near ν ψ (Atlas.extend s ∘ F) y := by
  let i := Atlas.morphism hF
  let V : Opens Y := Functions.pre (Functions.base i) U
  let t : B.Ring V := i.val.c.app (op U) s
  let a : A.Ring U := s
  have hy : y ∈ V := hx
  have ht : Atlas.extend t =ᶠ[𝓝 y] Atlas.extend a ∘ F := by
    filter_upwards [V.isOpen.mem_nhds hy] with w hw
    rw [extend_at t hw,Function.comp_apply,extend_at a (show F w ∈ U from hw)]
    exact Atlas.pullback i U a ⟨w,hw⟩
  have hm : localMap i y (A.object.space.presheaf.germ U (F y) hx s) =
      B.object.space.presheaf.germ V y hy t :=
    PresheafedSpace.stalkMap_germ_apply i.val.toHom U y hx s
  rw [hm,at_germ hψ t hy]
  exact ⟨fun h ↦ h.congr ht,fun h ↦ h.congr ht.symm⟩

include he in
theorem compare_germ (y : Y) (z : LocalRing A.object (F y)) :
    localMap (Atlas.morphism hF) y z ∈ (ideal B hψ).atPoint y ↔
      z ∈ (ideal A hφ).atPoint (F y) := by
  obtain ⟨U,hx,s,rfl⟩ := A.object.space.presheaf.exists_germ_eq z
  rw [mapped_germ hF hψ y (U := U) hx s,at_germ (X := X) (A := A) (U := U) hφ s hx]
  exact he _ _

end Multiplier

end ANNS.ChapterIII.ComplexGeometry
