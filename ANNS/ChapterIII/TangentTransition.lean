module

public import ANNS.ChapterIII.HypersurfacePull

/-! # ANNS III.1, p.375. Transition between independent orthonormal tangent frames -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 570000

namespace ANNS.ChapterIII.Hypersurface

open Complex
open scoped ComplexConjugate Classical

open Matrix ComplexTangent
open scoped Matrix ComplexOrder

open OneOne Wirtinger Asymptotics Filter Set Metric
open scoped Topology ContDiff

open Levi Defining Jacobian

variable {n m r : ℕ} {F : H n → H m} {G : H m → H n} {x : H n} {ρ : H m → ℝ}
  {U : Set (H n)} {V M : Set (H m)}

variable {W : Rect n r} {P : Rect m r}

theorem transition_pull (hr : DifferentiableAt ℝ ρ (F x)) (h : Biholomorphic F G U V)
    (hx : x ∈ U) (hw : Frame (tangent (ρ ∘ F) x) W) (hp : Frame (tangent ρ (F x)) P) :
    ∃ L : Mat r, L.det ≠ 0 ∧ P * L = hol F x * W := by
  let L := Pᴴ * (hol F x * W)
  have hf := (h.forward _ hx).differentiableAt
  have he : P * L = hol F x * W := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← mulVec_mulVec,show L = Pᴴ * (hol F x * W) from rfl,← mulVec_mulVec]
    apply hp.project
    rw [← mulVec_mulVec,mulVec_single_one,hol_mulVec]
    exact (tangent_pull_iff hr hf _).mp (hw.mem i)
  refine ⟨L,?_,he⟩
  rw [← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det,← Matrix.mulVec_injective_iff_isUnit]
  intro u v huv
  have hb := congrArg (P *ᵥ ·) huv
  simp only [mulVec_mulVec,he] at hb
  rw [← mulVec_mulVec,← mulVec_mulVec,hol_mulVec,hol_mulVec] at hb
  exact hw.injective ((h.differential hx).injective hb)

theorem gram_comp (hr : ContDiffAt ℝ 2 ρ (F x)) (hf : AnalyticAt ℂ F x) (W : Rect n r) :
    gram (ρ ∘ F) x W.col = gram ρ (F x) (hol F x * W).col := by
  have he (i) : (hol F x * W).col i = fderiv ℂ F x (W.col i) := by
    rw [← mulVec_single_one,← mulVec_mulVec,mulVec_single_one,hol_mulVec]
  ext i j
  simp only [gram,Matrix.of_apply,he,formula_128 hr hf]

theorem gram_transition (hr : ContDiffAt ℝ 2 ρ (F x)) (h : Biholomorphic F G U V)
    (hx : x ∈ U) (hw : Frame (tangent (ρ ∘ F) x) W) (hp : Frame (tangent ρ (F x)) P) :
    ∃ L : Mat r, L.det ≠ 0 ∧ gram (ρ ∘ F) x W.col = pull (gram ρ (F x) P.col) L := by
  obtain ⟨L,hl,he⟩ := transition_pull (hr.differentiableAt (by norm_num)) h hx hw hp
  refine ⟨L,hl,?_⟩
  rw [gram_comp hr (h.forward _ hx),← he,gram_rotate hr]

end ANNS.ChapterIII.Hypersurface
