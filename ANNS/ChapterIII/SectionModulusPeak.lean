module

public import ANNS.ChapterIII.CompactSpacePeaks
public import ANNS.ChapterIII.UnitaryFlatLines

/-! # ANNS III.2.130. Local constancy of a holomorphic section of locally constant modulus on the underlying space -/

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

namespace Potentials

open Reduction Plurisubharmonic Plurisubharmonic.Space Oka.Stein

variable {E : Type} {h : IsComplexSpace R} {ht : IsComplexSpace T}
    {φ : R ⟶ T} {u : R.space → WithBot ℝ} {g : R.space → ℝ} {l : ℕ∞ω}

namespace FlatLines
open Plurisubharmonic.Poles
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1900000
set_option maxRecDepth 5800

def logNorm (z : ℂ) := potential (fun _ : Unit ↦ z)

theorem logNorm_lt {z w : ℂ} (h : ‖z‖ < ‖w‖) : logNorm z < logNorm w := by
  have hp : 0 < ‖w‖ := lt_of_le_of_lt (norm_nonneg _) h
  have hs : sumSq (fun _ : Unit ↦ w) = ‖w‖ ^ 2 := by simp [sumSq]
  unfold logNorm
  conv_rhs => unfold potential; rw [hs,ite_eq_right (by positivity)]
  rw [potential_lt,Real.exp_log (by positivity)]
  simpa [sumSq] using pow_lt_pow_left₀ h (norm_nonneg z) (by decide : 2 ≠ 0)

theorem logNorm_eq {z w : ℂ} : logNorm z = logNorm w ↔ ‖z‖ = ‖w‖ := by
  constructor
  · intro h
    exact le_antisymm (le_of_not_gt (fun h' ↦ (logNorm_lt h').ne h.symm))
      (le_of_not_gt (fun h' ↦ (logNorm_lt h').ne h))
  · intro h
    simp only [logNorm,potential,sumSq,h]

theorem logNorm_le {z w : ℂ} (h : ‖z‖ ≤ ‖w‖) : logNorm z ≤ logNorm w :=
  h.eq_or_lt.elim (fun he ↦ (logNorm_eq.mpr he).le) (fun ht ↦ (logNorm_lt ht).le)

theorem logNorm_psh {s : Sections R.space U} (a : IsComplexSpace R)
    {v : R.space → ℂ} (hv : ∀ p : U, R.value p s = v p) :
    PshOn (base a) (logNorm ∘ v) U :=
  log_sections_on a (fun _ : Unit ↦ s) (v := fun _ ↦ v) (fun _ ↦ hv)

theorem same_norm {z w : ℂ} (h : ‖w‖ = ‖z‖) (e : ‖w+z‖ = ‖z+z‖) : w = z := by
  have hp := parallelogram_law_with_norm_mul ℝ w z
  have hq := parallelogram_law_with_norm_mul ℝ z z
  rw [e,h] at hp
  rw [sub_self,norm_zero] at hq
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith))

theorem modulus_peak {s : Sections R.space U} (a : IsComplexSpace R)
    {v : R.space → ℂ} (hv : ∀ p : U, R.value p s = v p) (hx : x ∈ U)
    (he : ∀ᶠ y in 𝓝 x, ‖v y‖ = ‖v x‖) : ∀ᶠ y in 𝓝 x, v y = v x := by
  let w := fun y ↦ v y + v x
  have h := logNorm_psh (s := s + SpaceBundle.Flat.constant R U (v x)) a
    (v := w) (fun p ↦ by rw [map_add,hv,SpaceBundle.Flat.eval_constant])
  have hm : IsLocalMax (logNorm ∘ w) x := by
    filter_upwards [he] with y hy
    apply logNorm_le
    unfold w
    exact (norm_add_le _ _).trans (by rw [hy,← two_smul ℝ (v x),norm_smul];simp; linarith)
  filter_upwards [he,lemma_2_90_germ (h x hx) hm] with y hy hw
  exact same_norm hy (logNorm_eq.mp hw)

end FlatLines

end Potentials

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
