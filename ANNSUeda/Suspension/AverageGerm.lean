module

public import ANNSUeda.Suspension.Average

/-! # ANNS IV.7. Normalization of the averaged one-variable germ. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
namespace ANNS.ChapterIV.Suspension
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4200

open ANNS ANNS.ChapterIII.EllipticVariation
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
namespace Data
variable (S : Data) {z u w : ℂ} {p q r : ℂ × ℂ}

namespace Solution

variable {S} (L : Solution S)

def average (w : ℂ) := ∫ t : ℝ in 0..1,L.H (t,w)

theorem real_mem (S : Data) (t : ℝ) : (t:ℂ) ∈ S.strip :=
  S.contains (by simp) (by simpa using S.upper.le)

theorem average_zero : L.average 0 = 0 := by
  unfold average
  simp only [L.vanishes _ (real_mem S _),intervalIntegral.integral_zero]

theorem average_has (hw : ∀ t ∈ Icc (0:ℝ) 1, ((t:ℂ),w) ∈ L.U) :
    HasDerivAt L.average (avg (dFirst (L.H ∘ Prod.swap)) w) w :=
  (avg_has (F := L.H ∘ Prod.swap) (x := w) (fun t ht =>
    ((L.regular _ (hw t ht)).of_le (by simp)).comp (w,(t:ℂ))
      (f := Prod.swap) (contDiffAt_snd.prodMk contDiffAt_fst))).2

theorem average_jet : HasDerivAt L.average 1 0 := by
  have he : avg (dFirst (L.H ∘ Prod.swap)) 0 = 1 := by
    have hv (t : ℝ) : dFirst (L.H ∘ Prod.swap) (0,t) = 1 := by
      have ht : ContDiffAt ℂ 1 (L.H ∘ Prod.swap) ((0:ℂ),(t:ℂ)) :=
        ((L.regular _ (L.zero _ (real_mem S t))).of_le (by simp)).comp (0,(t:ℂ))
          (f := Prod.swap) (contDiffAt_snd.prodMk contDiffAt_fst)
      exact (dFirst_has ht).unique (L.normalized _ (real_mem S t))
    simp [avg,hv]
  rw [← he]
  exact L.average_has (fun t _ => L.zero _ (real_mem S t))

theorem average_regular : AnalyticAt ℂ L.average 0 := by
  have hs : ∀ᶠ w in 𝓝 (0:ℂ), ∀ t ∈ Icc (0:ℝ) 1, ((t:ℂ),w) ∈ L.U := by
    apply tube isCompact_Icc
    intro t _
    have hc : ContinuousAt (fun p : ℂ × ℝ => ((p.2:ℂ),p.1)) (0,t) := by fun_prop
    exact hc.preimage_mem_nhds (L.isOpen.mem_nhds (L.zero _ (real_mem S t)))
  exact DifferentiableOn.analyticAt (s := {w | ∀ t ∈ Icc (0:ℝ) 1, ((t:ℂ),w) ∈ L.U})
    (fun _ hw => (L.average_has hw).differentiableAt.differentiableWithinAt) hs

end Solution

end Data

end
end ANNS.ChapterIV.Suspension
