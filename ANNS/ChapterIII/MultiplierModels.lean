module

public import ANNS.ChapterIII.MultiplierRadius
public import ANNS.ChapterIII.StalkToGerm

/-! # ANNS III.2.133. Equations (189) and (190), including the critical exponents -/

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

open Hardy Oka.HolGerm Oka.Grauert.Cut VanishingOrder
open scoped Weierstrass ENat
variable {ι : Type} [Fintype ι] {a : ℝ}

theorem normal_crossings {γ : ι → ℝ} {φ : (ι → ℂ) → EReal} {u : (ι → ℂ) → ℂ}
    (hγ : ∀ i, 0 ≤ γ i) (hu : AnalyticAt ℂ u 0)
    (hb : BoundedOff φ (prodLog γ) offPlanes) :
    Near volume φ u 0 ↔ ∀ j, (⌊γ j⌋₊ : ℕ∞) ≤ emultiplicity (axis j) (germ u hu) := by
  apply of_small
  filter_upwards [mini_exercise_2_63_i hγ hu hb,self_mem_nhdsWithin] with r hr h
  rw [polydisc h]
  exact hr

variable [Nonempty ι] {A : Atlas (W ι)} {ψ : W ι → EReal}

theorem radial {f : W ι → ℂ} (ha : 0 ≤ a)
    (hb : BoundedOff ψ (ballLog a) (fun v ↦ v ≠ 0)) (hf : AnalyticAt ℂ f 0) :
    Near volume ψ f 0 ↔ ofFun f hf ∈ maximal (W ι) ^ (⌊a⌋₊ + 1 - Fintype.card ι) :=
  of_small (mini_exercise_2_63_ii ha hb hf)

variable (hA : ∀ f : W ι → ℂ, A.Good f 0 ↔ AnalyticAt ℂ f 0)
    (hψ : Admissible volume ψ)

theorem formula_189 (ha : 0 ≤ a) (hb : BoundedOff ψ (ballLog a) (fun v ↦ v ≠ 0)) :
    (ideal A hψ).atPoint (0 : W ι) =
    Ideal.comap (EuclideanGerm.equivalence hA)
      (maximal (W ι) ^ (⌊a⌋₊ + 1 - Fintype.card ι)) := by
  apply Ideal.ext
  intro z
  obtain ⟨U,hx,s,rfl⟩ := A.object.space.presheaf.exists_germ_eq z
  let D : Opens (W ι) := U
  let f : A.Ring D := s
  have hf := (hA _).mp (Atlas.extend_good f hx)
  rw [Ideal.mem_comap,EuclideanGerm.equivalence_germ hA (D := D) hx f _ hf
    (fun y ↦ (Atlas.extend_eq f y).symm)]
  exact (at_germ hψ f hx).trans (radial ha hb hf)

end Multiplier

end ANNS.ChapterIII.ComplexGeometry
