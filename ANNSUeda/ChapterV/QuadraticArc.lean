module

public import ANNSUeda.ChapterV.QuadraticDirection

/-! # ANNS V.4.6(ii). Differentiation of a holomorphic disk with prescribed acceleration. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace ANNS.ChapterV
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 185000
set_option maxRecDepth 4096
variable {X : Type} [TopologicalSpace X] {Z : Set X}
  {u v ψ φ r s : X → ℝ} {a b c : ℝ}

open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.Hypersurface ANNS.ChapterIII.Jet
open scoped Laplacian
namespace Arc
variable {F : H 2 → ℝ} {p v w : H 2}

def path (p v w : H 2) (z : ℂ) := p + z • v + (z^2) • w

@[simp] theorem path_zero (p v w : H 2) : path p v w 0 = p := by simp [path]

theorem path_smooth (p v w : H 2) : ContDiff ℂ ∞ (path p v w) :=
  (contDiff_const.add (contDiff_id.smul contDiff_const)).add
    ((contDiff_id.pow 2).smul contDiff_const)

theorem deriv (p v w : H 2) (z u : ℂ) :
    fderiv ℝ (path p v w) z u = u • (v + (2 * z) • w) := by
  have h : HasDerivAt (path p v w) (v + (2 * z) • w) z := by
    have hd := (((hasDerivAt_id' z).smul_const v).const_add p).add
      (((hasDerivAt_id' z).pow 2).smul_const w)
    simp only [one_smul,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one] at hd
    exact hd
  rw [(h.hasFDerivAt.restrictScalars ℝ).fderiv]
  rfl

theorem second (p v w : H 2) (u : ℂ) :
    sndD (path p v w) 0 u u = (2 * u^2) • w := by
  have hd : ContDiffAt ℝ 2 (path p v w) 0 :=
    ((path_smooth p v w).restrict_scalars ℝ).contDiffAt.of_le (by simp)
  have eq : (fun z => fderiv ℝ (path p v w) z u) =
      (fun z : ℂ => u • v + z • ((2 * u) • w)) := by
    funext z
    rw [deriv,smul_add,smul_smul,smul_smul,show u * (2*z) = z * (2*u) by ring]
  rw [← eval_fderiv hd u u,eq]
  have he := ANNS.ChapterIII.Plurisubharmonic.line_deriv (u • v) ((2*u) • w) 0
  change fderiv ℝ (ANNS.ChapterIII.Plurisubharmonic.line (u • v) ((2*u) • w)) 0 u = _
  rw [he.fderiv]
  change u • ((2*u) • w) = _
  rw [smul_smul,show u*(2*u) = 2*u^2 by ring]

theorem path_real (p v w : H 2) : ContDiffAt ℝ 2 (path p v w) 0 :=
  ((path_smooth p v w).restrict_scalars ℝ).contDiffAt.of_le (by simp)

theorem jet (h : ContDiffAt ℝ 2 F p) (v w : H 2) (u : ℂ) :
    sndD (F ∘ path p v w) 0 u u =
      fderiv ℝ F p ((2 * u^2) • w) + sndD F p (u • v) (u • v) := by
  have hh : ContDiffAt ℝ 2 F (path p v w 0) := by rwa [path_zero]
  rw [sndD_comp hh (path_real p v w),second,deriv,path_zero,mul_zero,zero_smul,add_zero]

end Arc

end
end ANNS.ChapterV
