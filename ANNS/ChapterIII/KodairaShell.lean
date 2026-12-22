module

public import ANNS.ChapterIII.KodairaCompactLower
public import ANNS.ChapterIII.KodairaLogKernel

/-! # ANNS III.2.136. A uniform Hessian bound for all poles separated from the cutoff region -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Filter Set
open scoped Topology Classical


namespace KodairaEmbedding

open RankDescent Descent ANNS.ChapterII.Ringed.Descent.Frame
open Modules MonoidalCategory HolBundle
open scoped TensorProduct
set_option maxRecDepth 4096
set_option backward.defeqAttrib.useBackward true


open HolBundle.Presentation ANNS.ChapterII.Ringed.BundleSections
open ComplexTangent Bundle Atlas
open scoped CousinData.Vector Bundle
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {r n m : ℕ} {U V T : Opens X}
    {x : X} {ι : Type}


open Hodge OneOne Bidegree.FiberHodge
open scoped ComplexOrder ContDiff Matrix
variable {G R : OneOne.Mat n} {C D : ℝ}


open Plurisubharmonic Plurisubharmonic.Strict Plurisubharmonic.PotentialCurrent
open ComplexTangent Levi Wirtinger Hypersurface
open MeasureTheory HodgeVolume PointBlowup Multiplier

variable {p z : H n} {t : ℂ} {α : ℝ}


def dampedLog (χ : H n → ℝ) (α : ℝ) (p : H n) (t : ℂ) (z : H n) :=
  χ z ^ 2 * (α * logarithm p t z)

theorem damped_joint {χ : H n → ℝ} (h : t ≠ 0 ∨ z ≠ p)
    (hc : ContDiffAt ℝ ∞ χ z) (α : ℝ) :
    ContDiffAt ℝ ∞ (fun y : H n × H n × ℂ => dampedLog χ α y.2.1 y.2.2 y.1) (z,p,t) :=
  ((hc.comp _ contDiffAt_fst).pow 2).mul (contDiffAt_const.mul (logarithm_joint h))

theorem damped_at {χ : H n → ℝ} (h : t ≠ 0 ∨ z ≠ p)
    (hc : ContDiffAt ℝ ∞ χ z) (α : ℝ) :
    ContDiffAt ℝ ∞ (dampedLog χ α p t) z :=
  (hc.pow 2).mul (contDiffAt_const.mul (logarithm_at h))

open _root_.Metric

theorem shell_lower {K S : Set (H n)} (hK : IsCompact K) (hS : IsCompact S)
    (hsep : ∀ z ∈ S,∀ p ∈ K,z ≠ p) {χ : H n → ℝ} (hχ : ∀ z ∈ S,ContDiffAt ℝ ∞ χ z)
    {G : H n → OneOne.Mat n} (hc : ContinuousOn G S) (hp : ∀ z ∈ S, (G z).PosDef)
    (α : ℝ) :
    ∃ C : ℝ,0 ≤ C ∧ ∀ z ∈ S,∀ p ∈ K,∀ t ∈ closedBall (0 : ℂ) 1,
      Lower (G z) (Strict.matrix (dampedLog χ α p t) z) C := by
  let E := S ×ˢ (K ×ˢ closedBall (0 : ℂ) 1)
  have hE : IsCompact E := hS.prod (hK.prod (isCompact_closedBall _ _))
  let m := fun y : H n × H n × ℂ => Strict.matrix (dampedLog χ α y.2.1 y.2.2) y.1
  have hm : ContinuousOn m E := by
    rintro ⟨z,p,t⟩ ⟨hz,hp',_⟩
    exact (hessian_joint ((damped_joint (t := t) (Or.inr (hsep z hz p hp')) (hχ z hz) α).of_le
      (by simp))).continuousWithinAt
  have hr : ∀ y ∈ E,(m y).IsHermitian := by
    rintro ⟨z,p,t⟩ ⟨hz,hp',_⟩
    exact Plurisubharmonic.hermitian ((damped_at (t := t) (Or.inr (hsep z hz p hp'))
      (hχ z hz) α).of_le (by simp))
  obtain ⟨C,hC,he⟩ := compact_lower hE
    (hc.comp continuous_fst.continuousOn (fun _ h => h.1)) hm (fun _ h => hp _ h.1) hr
  exact ⟨C,hC,fun z hz p hp t ht => he (z,p,t) ⟨hz,hp,ht⟩⟩
end KodairaEmbedding

end ANNS.ChapterIII.ComplexGeometry
