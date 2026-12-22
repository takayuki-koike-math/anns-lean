module

public import ANNS.ChapterIII.ProjectionSeparation

/-! # ANNS III.2.99. Ordering the distinguished coordinate and the remaining complex coordinates -/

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

def pack : (ℂ × H p) ≃ₗ[ℂ] H n where
  toFun z i := Sum.elim (fun _ ↦ z.1) z.2 (b.symm i)
  invFun w := (w (b (.inl 0)),fun j ↦ w (b (.inr j)))
  left_inv z := by simp
  right_inv w := by
    funext i
    obtain ⟨i,rfl⟩ := b.surjective i
    cases i with
    | inl j => simp [Subsingleton.elim j 0]
    | inr j => simp
  map_add' u v := by
    funext i
    simp only [Pi.add_apply]
    cases b.symm i <;> rfl
  map_smul' t u := by
    funext i
    simp only [Pi.smul_apply]
    cases b.symm i <;> rfl

theorem pack_left (z : ℂ × H p) (i : Fin 1) : pack b z (b (.inl i)) = z.1 := by
  simp [pack]

theorem pack_right (z : ℂ × H p) (i : Fin p) : pack b z (b (.inr i)) = z.2 i := by
  simp [pack]

def packed := β.toLinearEquiv.trans (pack b)

def repack : (ℂ × Model p) ≃L[ℝ] H n :=
  ((ContinuousLinearEquiv.refl ℝ ℂ).prodCongr (Atlas.Paired.join p)).trans
    ((pack b).restrictScalars ℝ).toContinuousLinearEquiv

theorem packed_affine (z : ℂ × Model p) :
    packed β b (affine β z) = repack b z := by
  change pack b (β (β.symm (z.1,Atlas.Paired.join p z.2))) = _
  rw [β.apply_symm_apply]
  rfl

def square : Set ℂ := Complex.measurableEquivRealProd ⁻¹' (Icc 0 1 ×ˢ Icc 0 1)

theorem square_measure : volume square = 1 := by
  rw [square,Complex.volume_preserving_equiv_real_prod.measure_preimage
    ((measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet)]
  change (volume.prod volume) _ = _
  rw [Measure.prod_prod]
  simp

def cube (n : ℕ) : Set (H n) := univ.pi (fun _ ↦ square)

theorem cube_measure : volume (cube n) = 1 := by
  rw [cube,volume_pi,Measure.pi_pi]
  simp [square_measure]

end Lelong

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
