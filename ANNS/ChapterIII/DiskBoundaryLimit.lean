module

public import ANNS.ChapterIII.DiskBoundaryPeak

/-! # ANNS III.2.90. One boundary point dominates the central value for a decreasing sequence of continuous plurisubharmonic approximants. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.Maximum

open ANNS.OneVariable Real Metric MeasureTheory Filter Set
open scoped Topology ContDiff Classical

open ComplexTangent ComplexGeometry

variable {n m : ℕ} {U : Set (H n)} {f : H n → WithBot ℝ} {G : H n → ℝ}
    {D : Set ℂ} {z : ℂ} {ε r : ℝ} {γ : ℂ → H n}

variable {K : Set (ℂ × H n)} {p : ℂ × H n}

namespace DiskFamily

variable (Hk : DiskFamily K)
include Hk

theorem real_boundary (hu : IsOpen U) (hi : MapsTo Prod.snd K U)
    (hc : ContinuousOn G U) (hp : Psh U (Plane.ofReal G)) :
    ∃ p ∈ boundary K,G 0 ≤ G p.2 := by
  obtain ⟨p,hm,hmax⟩ := Hk.boundary_compact.exists_isMaxOn Hk.boundary_mem
    (hc.comp continuous_snd.continuousOn (hi.mono_left inter_subset_left))
  refine ⟨p,hm,le_of_not_gt fun hlt ↦ ?_⟩
  have h₀ : (0 : H n) ∈ U := hi Hk.center
  obtain ⟨t,x,ht,hx,hk⟩ := Hk.center_near
    ((hc.continuousAt (hu.mem_nhds h₀)).preimage_mem_nhds (lt_mem_nhds hlt))
  exact (show G p.2 < G x from hx).not_ge (Hk.le_boundary hu hi hc hp hmax ht hk)

theorem common_boundary (hu : IsOpen U) (hi : MapsTo Prod.snd K U)
    {F : ℕ → H n → ℝ} (hc : ∀ j,ContinuousOn (F j) U)
    (hp : ∀ j,Psh U (Plane.ofReal (F j))) (hd : ∀ y ∈ U,Antitone fun j ↦ F j y)
    {b : ℝ} (hb : ∀ j,b ≤ F j 0) :
    ∃ p ∈ boundary K,∀ j,b ≤ F j p.2 := by
  let S (j : ℕ) := {p ∈ boundary K | b ≤ F j p.2}
  have hx (j : ℕ) : IsClosed (S j) :=
    Hk.boundary_compact.isClosed.isClosed_le continuousOn_const
      ((hc j).comp continuous_snd.continuousOn (hi.mono_left inter_subset_left))
  have hm (j : ℕ) : S (j+1) ⊆ S j :=
    fun _ h ↦ ⟨h.1,h.2.trans (hd _ (hi h.1.1) (Nat.le_succ j))⟩
  have hn (j : ℕ) : (S j).Nonempty := by
    obtain ⟨p,hk,he⟩ := Hk.real_boundary hu hi (hc j) (hp j)
    exact ⟨p,hk,(hb j).trans he⟩
  obtain ⟨y,hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    S hm hn (Hk.boundary_compact.of_isClosed_subset (hx 0) (fun _ h ↦ h.1)) hx
  exact ⟨y,(mem_iInter.mp hy 0).1,fun j ↦ (mem_iInter.mp hy j).2⟩

theorem psh_boundary (hu : IsOpen U) (hi : MapsTo Prod.snd K U)
    {F : ℕ → H n → ℝ} (hc : ∀ j,ContinuousOn (F j) U)
    (hp : ∀ j,Psh U (Plane.ofReal (F j))) (hd : ∀ y ∈ U,Antitone fun j ↦ F j y)
    (he : EqOn (fun y ↦ ⨅ j,Plane.ofReal (F j) y) f U) :
    ∃ p ∈ boundary K,f 0 ≤ f p.2 := by
  by_cases h : f 0 = ⊥
  · obtain ⟨p,hp⟩ := Hk.boundary_mem
    exact ⟨p,hp,h.trans_le bot_le⟩
  obtain ⟨b,hb⟩ := WithBot.ne_bot_iff_exists.mp h
  have hl : ∀ j,b ≤ F j 0 := fun j ↦ WithBot.coe_le_coe.mp (hb.trans_le
    ((he (show (0 : H n) ∈ U from hi Hk.center)).symm.trans_le (ciInf_le (OrderBot.bddBelow _) j)))
  obtain ⟨y,hy,hg⟩ := Hk.common_boundary hu hi hc hp hd hl
  exact ⟨y,hy,hb.symm.trans_le ((le_ciInf fun j ↦ WithBot.coe_le_coe.mpr (hg j)).trans_eq
    (he (hi hy.1)))⟩

end DiskFamily

end ANNS.ChapterIII.Plurisubharmonic.Maximum
