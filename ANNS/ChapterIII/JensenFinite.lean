module

public import ANNS.ChapterIII.JensenPsh
public import ANNS.ChapterIII.TruncationLimit

/-! # ANNS III.2.85. Identification with the ordinary composition for finite values. No common lower bound on the domain is required. -/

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

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
theorem compose_finite (hm : Monotone χ) (ha : ∀ i,F i a ≠ ⊥) :
    compose χ F a = (χ (fun i ↦ realValue (F i) a) : WithBot ℝ) := by
  obtain ⟨j,hj⟩ := (eventually_all.mpr fun i ↦ cut_eventual (ha i)).exists
  apply le_antisymm
  · refine le_trans (ciInf_le (OrderBot.bddBelow _) j) ?_
    exact WithBot.coe_le_coe.mpr (hm fun i ↦ (hj i).le)
  exact le_ciInf fun k ↦ WithBot.coe_le_coe.mpr (hm fun i ↦ finite_cut (ha i) _)

theorem finite (ho : IsOpen U) (hf : ∀ i,Psh U (F i))
    (hc : ConvexOn ℝ univ χ) (hm : Monotone χ) (h : ∀ i, ∀ a ∈ U,F i a ≠ ⊥) :
    Psh U (Plane.ofReal (fun a ↦ χ (fun i ↦ realValue (F i) a))) :=
  (extended ho hf hc hm).congr ho (fun _ ha ↦ compose_finite hm (fun i ↦ h i _ ha))

theorem real_comp {g : ι → E → ℝ} (ho : IsOpen U) (hg : ∀ i,Psh U (Plane.ofReal (g i)))
    (hc : ConvexOn ℝ univ χ) (hm : Monotone χ) :
    Psh U (Plane.ofReal (fun a ↦ χ (fun i ↦ g i a))) := by
  simpa [realValue,Plane.ofReal] using finite ho hg hc hm (fun _ _ _ ↦ WithBot.coe_ne_bot)

end ANNS.ChapterIII.Plurisubharmonic.Jensen
