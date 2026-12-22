module

public import ANNS.ChapterIII.KazamaTwoAnnuli

/-! # ANNS III.2.199. Every analytic 1-cochain differs by an explicit coboundary from a pure seam average -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Kazama.Suspension

set_option backward.defeqAttrib.useBackward true
open Set Filter Function Metric ANNS Topology
open scoped Topology
open ANNS.AnnularCauchy Oka.Cauchy
variable {U V : Opens ℂ} {r R s t ρ : ℝ} {u z w a : ℂ}
variable {F G : ℂ × ℂ → ℂ}
variable (A : Windows a) (c : Circular U) (hu : ‖u‖ = 1)

theorem rest_part (hf : Regular U r R F) (p : 0 < r) (h : r < R) :
    ZeroPart U R (rest r R F) :=
  ⟨rest_hol hf p h,fun w _ => rest_zero r R F w⟩

theorem negative_part (hf : Regular U r R F) (p : 0 < r) (h : r < R) :
    ZeroPart U r⁻¹ (minus r R F) :=
  ⟨minus_hol hf p h,fun w _ => minus_zero r R F w⟩

theorem only_fibre {g : ℂ → ℂ} (h : AnalyticOnNhd ℂ g U) (r R : ℝ) :
    Regular U r R (fun x => g x.2) :=
  fun x hx => (h x.2 hx.2).comp analyticAt_snd

include c hu in
theorem coboundary (hf : Regular U A.m A.M F) (hg : Regular U A.l A.h G) :
    ∃ B D : ℂ × ℂ → ℂ, Regular U A.l A.M B ∧ Regular U A.m A.top D ∧
      (∀ z ∈ annulus A.m A.M,∀ w ∈ U,D (z,w) - B (z,w) = F (z,w)) ∧
      ∀ z ∈ annulus A.l A.h,∀ w ∈ U,D (a*z,u*w) - B (z,w) =
        G (z,w) - (average A.l A.h G w - average A.m A.M F w) := by
  obtain ⟨P,Q,hP,hQ,m,n⟩ := positive_pair A c hu
    (rest_part hf A.mpos A.middle) (rest_part hg A.pos A.seam)
  obtain ⟨L,T,hL,hT,i,j⟩ := negative_pair A c hu
    (negative_part hf A.mpos A.middle) (negative_part hg A.pos A.seam)
  let B := combine P L - fun x : ℂ × ℂ => average A.m A.M F x.2
  have k : Regular U A.l A.M B := (combine_hol A.pos hP.1 hL.1).sub
    (only_fibre (average_hol hf A.mpos A.middle) _ _)
  refine ⟨B,combine Q T,k,combine_hol A.mpos hQ.1 hT.1,?_,?_⟩
  · intro z hz w hw
    change Q (z,w) + T (z⁻¹,w) - (P (z,w) + L (z⁻¹,w) - average A.m A.M F w) = _
    rw [decompose hf A.mpos A.middle hz hw,← m,← i]
    ring
  intro z hz w hw
  change Q (a*z,u*w) + T ((a*z)⁻¹,u*w) -
    (P (z,w) + L (z⁻¹,w) - average A.m A.M F w) = _
  rw [decompose hg A.pos A.seam hz hw,← n z hz w hw,← j z hz w hw]
  ring

end ANNS.ChapterIII.Kazama.Suspension

