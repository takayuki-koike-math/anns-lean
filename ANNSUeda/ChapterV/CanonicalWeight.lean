module

public import ANNSUeda.ChapterV.EscapeGerm
public import ANNS.ChapterIII.HartogsSubharmonic

/-! # ANNS V.4.4–5. Semipositivity of the canonical singular metric with its actual pole values. -/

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


namespace DiscWeights
open ANNS.OneVariable ANNS.ChapterIII.Plurisubharmonic Real Metric
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [ChartedSpace E X]
  {U V : Set X} {f g : X → WithBot ℝ} {x : X}
local notation "Iₑ" => 𝓘(ℂ,E)

variable {J : Type} {D : Divisor E Z J}
  {φ : J → X → WithBot ℝ}

open ANNS.ChapterIII.Hartogs

def logAbs (w : ℂ) : WithBot ℝ := scaledLog 0 id w

theorem on_logAbs {w : X → ℂ} (ho : IsOpen U) (hw : ContMDiffOn Iₑ 𝓘(ℂ) ∞ w U) :
    On E U (logAbs ∘ w) := by
  constructor
  · intro x hx a ha
    cases a with
    | bot => exact (not_lt_bot ha).elim
    | coe b =>
      have h : ‖w x‖ < Real.exp b ^ (0+1:ℕ) :=
        (scaledLog_lt (f := id) (z := w x) 0 b).mp ha
      filter_upwards [(hw.continuousOn x hx).norm.eventually (gt_mem_nhds h)] with y hy
      exact (scaledLog_lt (f := id) (z := w y) 0 b).mpr hy
  · intro V hV d hd hm
    apply scaledLog_subharmonic (f := w ∘ d) 0 hV
    intro z hz
    exact (((hw.contMDiffAt (ho.mem_nhds (hm hz))).comp z
      (hd.contMDiffAt (hV.mem_nhds hz))).contDiffAt.differentiableAt
        (by simp)).differentiableWithinAt

namespace Divisor
variable (D : Divisor E Z J)

/-- Weights of the metric usually denoted by h_sing,D. -/
def canonical (i : J) (x : X) : WithBot ℝ := logAbs (D.eqn i x) + logAbs (D.eqn i x)

theorem pole (i : J) (x : X) (hx : x ∈ D.patch i) (hz : x ∈ Z) : D.canonical i x = ⊥ := by
  simp [canonical,logAbs,scaledLog,(D.vanishes i x hx).mpr hz]

theorem away (i : J) (x : X) (hx : x ∈ D.patch i \ Z) :
    D.canonical i x = ↑(logSq (D.eqn i x)) := by
  simp [canonical,logAbs,scaledLog,D.nz i x hx,logSq]

theorem canonical_psh : PshMetric D D.canonical := by
  constructor
  · intro i
    have h := on_logAbs (D.op i) (D.hol i)
    exact h.add h
  intro i j x hx
  by_cases hz : x ∈ Z
  · rw [D.pole i x hx.1 hz,D.pole j x hx.2 hz,WithBot.bot_add]
  rw [D.away i x ⟨hx.1,hz⟩,D.away j x ⟨hx.2,hz⟩,D.relation i j x hx,
    logSq_mul (D.nonzero i j x hx) (D.nz _ _ ⟨hx.2,hz⟩),WithBot.coe_add,add_comm]

end Divisor

end DiscWeights

end
end ANNS.ChapterV
