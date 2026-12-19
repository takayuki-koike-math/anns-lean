module

public import ANNS.ChapterIII.RemovingPointPoles

/-! # ANNS III.2.103. Uniform bound on finite sets of plane poles by the disk comparison principle -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.LelongNumber

open Set Filter Topology Metric TopologicalSpace MeasureTheory ANNS.OneVariable
open scoped Classical Topology ContDiff
variable {E F : Type} [NormedAddCommGroup E]
    [NormedAddCommGroup F]
    {x y : E} {u v : E → WithBot ℝ} {D : Set E} {c b M R r : ℝ}

open InnerProductSpace
open scoped Laplacian ENat

variable {f : ℂ → ℂ} {z : ℂ} {w : ℂ → WithBot ℝ} {U : Set ℂ}

theorem pole_card_bound (ho : IsOpen U) (hw : SubharmonicOn w U)
    (hb : 0 ≤ b) (hc : b < c) {x y : ℂ} {A B d : ℝ}
    (hi : closedBall x R ⊆ U) (hy : y ∈ closedBall x R)
    (hd : (d : WithBot ℝ) ≤ w y) (hm : ∀ z ∈ sphere x R,w z ≤ (M : WithBot ℝ))
    (s : Finset ℂ) (hr : ∀ p ∈ s,Rate w p c)
    (hl : ∀ p ∈ s, y ≠ p ∧ B ≤ -b * logSqDist p y)
    (hu : ∀ p ∈ s, ∀ z ∈ sphere x R,z ≠ p ∧ -b * logSqDist p z ≤ A) :
    d + (s.card:ℝ) * B ≤ M + (s.card:ℝ) * A := by
  induction s using Finset.induction_on generalizing w d M with
  | empty =>
    have he := hw.compare (v := fun _ ↦ M) hi (harmonicOnNhd_const _)
      continuous_const.continuousOn.upperSemicontinuousOn
      (fun z hz ↦ clip_le_iff.mpr ⟨le_rfl,hm z hz⟩) hy
    simpa using WithBot.coe_le_coe.mp (hd.trans (clip_le_iff.mp he).2)
  | @insert p s hp ih =>
    have hps := Finset.mem_insert_self p s
    have hv := removePoint_subharmonic ho hw hb hc (hr p hps)
    have h' : (↑(d+B) : WithBot ℝ) ≤ removePoint b p w y := by
      rw [removePoint_value _ _ _ (hl p hps).1,WithBot.coe_add]
      exact add_le_add hd (WithBot.coe_le_coe.mpr (hl p hps).2)
    have hm' (z) (hz : z ∈ sphere x R) : removePoint b p w z ≤ (↑(M+A) : WithBot ℝ) := by
      rw [removePoint_value _ _ _ (hu p hps z hz).1,WithBot.coe_add]
      exact add_le_add (hm z hz) (WithBot.coe_le_coe.mpr (hu p hps z hz).2)
    have he := ih hv h' hm'
      (fun z hz ↦ removePoint_rate (p := p) (z := z) w (fun eq ↦ hp (eq ▸ hz)) b
        (hr _ (Finset.mem_insert_of_mem hz)))
      (fun z hz ↦ hl _ (Finset.mem_insert_of_mem hz))
      (fun z hz ↦ hu _ (Finset.mem_insert_of_mem hz))
    rw [Finset.card_insert_of_notMem hp,Nat.cast_succ]
    linarith

end ANNS.ChapterIII.Plurisubharmonic.LelongNumber
