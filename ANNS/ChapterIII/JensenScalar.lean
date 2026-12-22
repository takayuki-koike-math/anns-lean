module

public import ANNS.ChapterIII.JensenFinite
public import Mathlib.Topology.Order.WithTop

/-! # ANNS III.2.85. The scalar extension at −∞ is the genuine limit, finite or not. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.Jensen

open ANNS.OneVariable Real Metric MeasureTheory Filter Set
open scoped Topology ContDiff Classical

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {U : Set E} {f : E → WithBot ℝ} {a v : E} {r : ℝ}
  {ι : Type} [Fintype ι] {χ : (ι → ℝ) → ℝ} {F : ι → E → WithBot ℝ}

variable {q : ℝ → ℝ}

def extend (q : ℝ → ℝ) (s : WithBot ℝ) : WithBot ℝ :=
  if s = ⊥ then ⨅ t : ℝ, (q t : WithBot ℝ) else q (s.unbotD 0)

theorem extend_coe (q : ℝ → ℝ) (t : ℝ) : extend q t = q t := by simp [extend]

theorem extend_limit (hm : Monotone q) :
    Tendsto (fun t : ℝ ↦ (q t : WithBot ℝ)) atBot (𝓝 (extend q ⊥)) := by
  simp only [extend,ite_true]
  exact tendsto_atBot_ciInf (fun _ _ h ↦ WithBot.coe_le_coe.mpr (hm h)) (OrderBot.bddBelow _)

theorem scalar (ho : IsOpen U) (hf : Psh U f)
    (hc : ConvexOn ℝ univ q) (hm : Monotone q) : Psh U (extend q ∘ f) := by
  let χ : (Unit → ℝ) → ℝ := fun v ↦ q (v ())
  have h : ConvexOn ℝ univ χ :=
    ⟨convex_univ,fun x _ y _ _ _ ha hb he ↦ hc.2 (x := x ()) (y := y ()) trivial trivial ha hb he⟩
  have hu : Monotone χ := fun _ _ e ↦ hm (e ())
  apply (extended ho (F := fun _ : Unit ↦ f) (fun _ ↦ hf) h hu).congr ho
  intro x _
  by_cases hx : f x = ⊥
  · rw [Function.comp_apply,hx,extend,ite_eq_left rfl]
    apply le_antisymm
    · apply le_ciInf
      intro t
      obtain ⟨j,hj⟩ := exists_nat_gt (-t)
      refine le_trans (ciInf_le (OrderBot.bddBelow _) j) (WithBot.coe_le_coe.mpr (hm ?_))
      change cut (-↑j) f x ≤ t
      simp only [cut,hx,WithBot.unbotD_bot,max_self]
      linarith
    exact le_ciInf fun j ↦ ciInf_le (OrderBot.bddBelow _) (cut (-↑j) f x)
  rw [compose_finite hu (fun _ ↦ hx),Function.comp_apply,extend,ite_eq_right hx]
  rfl

end ANNS.ChapterIII.Plurisubharmonic.Jensen
