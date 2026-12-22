module

public import ANNS.ChapterIII.ProjectionPacking

/-! # ANNS III.2.99. Real paired coordinates have unit Haar volume in the complex unit cube -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Integration

open Reduction Modification Resolution Dimension LocRingSpC
attribute [local instance] OpenLift.incl_open
open scoped ENat

variable {p q : ℕ} {S : LocRingSpC} {π : T ⟶ R}

open Source
open scoped ComplexOrder

variable (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (C : Centers h a) (K : CompactExhaustion R.space)

open Slicing Atlas.Paired MeasureTheory DivisorCurrent
open Weil (Component Divisor meeting on_compact)

namespace Lelong

open Atlas VanishingOrder Along LocalEquation
open Oka (HolGerm)
open scoped Weierstrass

variable (β : H n ≃L[ℂ] ℂ × H p)

open Matrix Positivity OneOne
open scoped Matrix ComplexConjugate ENNReal
variable (b : Fin 1 ⊕ Fin p ≃ Fin n)

theorem join_cube (z : Model p) :
    Atlas.Paired.join p z ∈ cube p ↔ z ∈ univ.pi (fun _ ↦ Icc (0:ℝ) 1) := by
  have he (i : Fin p) :
      Atlas.Paired.join p z i ∈ square ↔ z (index i 0) ∈ Icc (0:ℝ) 1 ∧
        z (index i 1) ∈ Icc (0:ℝ) 1 := by
    change (Atlas.Paired.join p z i).re ∈ Icc _ _ ∧
      (Atlas.Paired.join p z i).im ∈ Icc _ _ ↔ _
    simp only [join_apply,Complex.add_re,Complex.add_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.mul_I_re,Complex.mul_I_im,neg_zero,add_zero,zero_add]
  constructor
  · intro h i _
    obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective i
    have hh := (he i).mp (h i trivial)
    fin_cases j
    · exact hh.1
    · exact hh.2
  · exact fun h i _ ↦ (he i).mpr ⟨h _ trivial,h _ trivial⟩

theorem repack_cube :
    repack b ⁻¹' cube n = square ×ˢ (univ.pi (fun _ ↦ Icc (0:ℝ) 1) : Set (Model p)) := by
  ext ⟨w,z⟩
  change pack b (w,Atlas.Paired.join p z) ∈ cube n ↔ w ∈ square ∧ z ∈ _
  rw [← join_cube]
  constructor
  · intro h
    constructor
    · simpa only [pack_left] using h (b (.inl 0)) trivial
    intro i _
    simpa only [pack_right] using h (b (.inr i)) trivial
  · rintro ⟨hw,hz⟩ i -
    obtain ⟨i,rfl⟩ := b.surjective i
    cases i with
    | inl i => rw [pack_left]; exact hw
    | inr i => rw [pack_right]; exact hz i trivial

theorem repack_volume : volume (repack b ⁻¹' cube n) = 1 := by
  rw [repack_cube]
  change (volume.prod volume) _ = _
  rw [Measure.prod_prod,square_measure,volume_pi,Measure.pi_pi]
  simp

end Lelong

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
