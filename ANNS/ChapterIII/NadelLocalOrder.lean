module

public import ANNS.ChapterIII.NadelCenter
public import ANNS.ChapterIII.NadelPole

/-! # ANNS III.2.134. Recovering intrinsic jets from a weighted error estimate on one chart -/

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

open PointBlowup Hardy Oka.HolGerm
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {x : X}
    {U V : Opens X} {n d : ℕ} (c : Center A x n) {φ : X → EReal}

def poleWeight (φ : X → EReal) (d : ℕ) (z : model n) : EReal :=
  φ (parameter c z) + (pole d z : EReal)

/-- Reading the discrepancy of two actual sections requires no extension beyond their domains. -/
theorem jets_of_integral {C : ℝ} (hb : ∀ᶠ y in 𝓝 x, φ y ≤ C)
    (hx : x ∈ U) (hy : x ∈ V) (f : A.Ring U) (F : A.Ring V)
    (hi : Near volume (poleWeight c φ d)
      ((Atlas.extend f ∘ parameter c) - (Atlas.extend F ∘ parameter c)) 0) :
    A.object.space.presheaf.germ U x hx f - A.object.space.presheaf.germ V x hy F ∈
      IsLocalRing.maximalIdeal (LocalRing A.object x) ^ (d+1) := by
  rw [← centered_power c, map_sub, centered_germ c hx f, centered_germ c hy F]
  have ha := (in_coordinates c hx f).sub (in_coordinates c hy F)
  exact order_of_integral (φ := φ ∘ parameter c) (d := d) ha ((parameter_tendsto c).eventually hb) hi

theorem jets_psh {u : X → WithBot ℝ} (hu : A.PshOn u univ)
    (hx : x ∈ U) (hy : x ∈ V) (f : A.Ring U) (F : A.Ring V)
    (hi : Near volume (poleWeight c (extended ∘ u) d)
      ((Atlas.extend f ∘ parameter c) - (Atlas.extend F ∘ parameter c)) 0) :
    A.object.space.presheaf.germ U x hx f - A.object.space.presheaf.germ V x hy F ∈
      IsLocalRing.maximalIdeal (LocalRing A.object x) ^ (d+1) := by
  obtain ⟨C,hc⟩ := upper_near (psh_upper hu) x
  exact jets_of_integral c (φ := extended ∘ u) hc hx hy f F hi

end Multiplier

end ANNS.ChapterIII.ComplexGeometry
