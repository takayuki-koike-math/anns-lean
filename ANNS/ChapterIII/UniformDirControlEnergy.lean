module

public import ANNS.ChapterIII.UniformDirDipole
public import ANNS.ChapterIII.DirichletPoincareDisk

/-! # ANNS III.2.176. The Dirichlet integral on the surface. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 5200

open Function Filter Set Metric
open scoped Topology Classical ComplexConjugate
namespace ANNS.ChapterIII.Uniformization

variable {z w a b : ℂ} {U V : Set ℂ} {f g : ℂ → ℂ} {r : ℝ}

open ComplexTangent ComplexGeometry ComplexGeometry.Atlas
open ComplexGeometry.TranslationCurve (chart good_chart_iff)
open ComplexGeometry.Tangent (disk diskAtlas)

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {A : Atlas X} {B : Atlas Y} {x i : X} {F : X → ℂ} {G : Y → X}

open MeasureTheory TopologicalSpace
open TranslationCurve (jac)
open Hypersurface (plane)
open scoped ENNReal ContDiff

namespace Surface

variable {p j : X} {S T : Set X} {D : Surface A}

variable {u v : X → ℝ} {W Z : X → ℂ} {h : ℝ → ℝ}

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]
open Planar.Poincare

def total (D : Surface A) (u : X → ℝ) := ∫ x, ‖D.grad u x‖^2 ∂D.μ

structure FiniteEnergy (D : Surface A) (u : X → ℝ) : Prop where
  smooth : ∀ x,D.C u x
  mem : MemLp (D.grad u) 2 D.μ

namespace FiniteEnergy


theorem nonneg (D : Surface A) (u : X → ℝ) : 0 ≤ D.total u :=
  integral_nonneg (fun _ => sq_nonneg _)

theorem sub (hu : D.FiniteEnergy u) (hv : D.FiniteEnergy v) : D.FiniteEnergy (u-v) := by
  refine ⟨fun x => (hu.smooth x).sub (hv.smooth x),?_⟩
  exact (hu.mem.sub hv.mem).ae_eq (ae_of_all _ fun x => (grad_sub (hu.smooth x) (hv.smooth x)).symm)

theorem integral (hu : D.FiniteEnergy u) (hU : MeasurableSet U) (hi : U ⊆ (D.c i).target) :
    (∫ z in U, ‖Planar.grad (u ∘ (D.c i).symm) z‖ ^ 2) ≤ D.total u := by
  have he := (memLp_two_iff_integrable_sq_norm hu.mem.aestronglyMeasurable).mp hu.mem
  have hh := integral_symm hU hi he.aestronglyMeasurable.restrict
  have hs : (∫ x in (D.c i).symm '' U,‖D.grad u x‖^2 ∂D.μ) ≤ D.total u :=
    setIntegral_le_integral he (ae_of_all _ fun _ => sq_nonneg _)
  rw [hh] at hs
  refine le_of_eq_of_le (setIntegral_congr_fun hU ?_) hs
  intro z hz
  dsimp only
  rw [grad_chart (hi hz) (hu.smooth _),norm_mul,mul_pow,smul_eq_mul,← mul_assoc,
    frame_chart (hi hz),one_mul]

end FiniteEnergy

end Surface

end ANNS.ChapterIII.Uniformization
