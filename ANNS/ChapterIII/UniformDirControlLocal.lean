module

public import ANNS.ChapterIII.UniformDirControlLift

/-! # ANNS III.2.176. Local control by a computable coordinate mean. -/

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

def deviation (D : Surface A) (S : Set X) (u : X → ℝ) (b : ℝ) :=
  ∫ x in S, (u x-b)^2 ∂D.μ

def Controlled (D : Surface A) (S : Set X) (c : (X → ℝ) → ℝ) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ u,D.FiniteEnergy u → D.deviation S u (c u) ≤ M * D.total u

namespace FiniteEnergy


theorem pull_variance (hu : D.FiniteEnergy u) (hk : IsCompact U) (hi : U ⊆ (D.c i).target)
    {v : ℂ → ℝ} (hd : ContDiff ℝ ∞ v)
    (he : ∀ z ∈ U,v =ᶠ[𝓝 z] u ∘ (D.c i).symm)
    {M : ℝ} (hm : ∀ z ∈ U,D.ρ i z ≤ M) (b : ℝ) :
    D.deviation ((D.c i).symm '' U) u b ≤ M * ∫ z in U,(v z - b)^2 := by
  have hf : Continuous (fun x => (u x - b)^2) := (hu.cont.sub continuous_const).pow 2
  rw [deviation,integral_symm hk.measurableSet hi hf.aestronglyMeasurable,← integral_const_mul]
  have hc := (D.smooth i).continuousOn.mono hi
  have hu' := hu.cont.comp_continuousOn ((D.c i).continuousOn_symm.mono hi)
  refine setIntegral_mono_on ((hc.smul
    ((hu'.sub continuousOn_const).pow 2)).integrableOn_compact hk)
    ((continuous_const.mul ((hd.continuous.sub continuous_const).pow 2)).continuousOn.integrableOn_compact hk)
    hk.measurableSet ?_
  intro z hz
  rw [(he _ hz).eq_of_nhds]
  exact mul_le_mul_of_nonneg_right (hm _ hz) (sq_nonneg _)

theorem on_disk [T2Space X] (D : Surface A) (i : X) (z : ℂ)
    (hr : 0 < r) (hi : closedBall z (3*r) ⊆ (D.c i).target) :
    D.Controlled ((D.c i).symm '' closedBall z r)
      (fun u => mean z r (u ∘ (D.c i).symm)) := by
  have hj : closedBall z r ⊆ closedBall z (3*r) := closedBall_subset_closedBall (by linarith)
  have hk := isCompact_closedBall z r
  obtain ⟨M,hn,hm⟩ := density_bound hk (hj.trans hi)
  refine ⟨M * constant z r,mul_nonneg hn (Planar.Poincare.nonneg _ _),fun u hu => ?_⟩
  obtain ⟨v,hv,he⟩ := hu.lift (isCompact_closedBall _ _) hi
  have h (w : ℂ) (hw : w ∈ closedBall z r) := he w (hj hw)
  have ha : mean z r v = mean z r (u ∘ (D.c i).symm) := by
    unfold mean
    rw [setIntegral_congr_fun measurableSet_closedBall
      (show EqOn v (u ∘ (D.c i).symm) (closedBall z r) from fun _ hx => (h _ hx).eq_of_nhds)]
  dsimp only
  rw [← ha,mul_assoc]
  refine le_trans (hu.pull_variance hk (hj.trans hi) hv h hm _) (mul_le_mul_of_nonneg_left ?_ hn)
  exact (Planar.Poincare.disk hv z hr).trans (mul_le_mul_of_nonneg_left
    (hu.pull_energy (isCompact_closedBall _ _) hi he) (Planar.Poincare.nonneg _ _))

end FiniteEnergy

end Surface

end ANNS.ChapterIII.Uniformization
