module

public import ANNS.ChapterIII.CurveTranslationLaw

/-! # ANNS III.2.178. Dyadic subdivision stabilizes for every complex time -/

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

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

open Atlas Bundle HolBundle Matrix
open scoped Bundle CousinData.Vector

namespace TranslationCurve

open HolBundle.Presentation

variable {A : Atlas X} {b : A.Pure 1} (e : (Tangent.canonical b).data.Frame ⊤)

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5200
open ANNS.ChapterIII.Hypersurface (plane)
open Function
variable {i j x : X} {f : X → ℂ} {z : ℂ}


open Metric

namespace System

variable {e} (S : System e) {w a : ℂ}

def small (z : ℂ) (m : ℕ) := z * (2⁻¹:ℂ)^m

theorem half (z : ℂ) (m : ℕ) : small z (m+1) + small z (m+1) = small z m := by
  rw [small,pow_succ,small]
  ring

theorem bound (z : ℂ) (m : ℕ) : ‖small z (m+1)‖ ≤ ‖small z m‖ := by
  rw [show small z (m+1) = small z m * 2⁻¹ by rw [small,small,pow_succ,mul_assoc],norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (by norm_num)

theorem small_eventually (z : ℂ) : ∀ᶠ n in atTop,‖small z n‖ < S.r := by
  have h : Tendsto (small z) atTop (𝓝 0) := by
    have ht := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one
      (x:=(2⁻¹:ℂ)) (by norm_num)).const_mul z
    simpa only [mul_zero] using (show Tendsto (small z) atTop (𝓝 (z * (0:ℂ))) from ht)
  exact h.norm.eventually (gt_mem_nhds (by simpa using S.pos))

def iterateAt (z : ℂ) (m : ℕ) : X → X := (S.move (small z m))^[2^m]

theorem local_add [T2Space X] (hw : ‖w‖ < S.r) (hz : ‖z‖ < S.r)
    (hs : ‖w+z‖ < S.r) : S.move (w+z) = S.move w ∘ S.move z :=
  funext fun x => S.move_add x hw hz hs

theorem next_eq [T2Space X] (z : ℂ) {m : ℕ} (h : ‖small z m‖ < S.r) :
    S.iterateAt z (m+1) = S.iterateAt z m := by
  have h' := (bound z m).trans_lt h
  have he := S.local_add h' h' (by rw [half]; exact h)
  rw [half] at he
  rw [iterateAt,iterateAt,pow_succ',iterate_mul,he]
  simp only [iterate_succ,iterate_zero,id_comp]

theorem stable [T2Space X] (z : ℂ) {m : ℕ} (h : ‖small z m‖ < S.r) :
    ∀ n ≥ m, S.iterateAt z n = S.iterateAt z m := by
  intro n hn
  suffices ‖small z n‖ < S.r ∧ S.iterateAt z n = S.iterateAt z m from this.2
  induction n, hn using Nat.le_induction with
  | base => exact ⟨h,rfl⟩
  | succ n _ ih =>
    exact ⟨(bound z n).trans_lt ih.1,(S.next_eq z ih.1).trans ih.2⟩

end System

end TranslationCurve

end ANNS.ChapterIII.ComplexGeometry
