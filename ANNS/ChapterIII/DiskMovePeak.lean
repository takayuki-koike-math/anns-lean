module

public import ANNS.ChapterIII.DiskContactCounter

/-! # ANNS III.2.88. Moving a local maximum off the common polar set. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2270000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.DiskExtension

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5600
open ANNS.ChapterIII ANNS.OneVariable ComplexTangent ComplexGeometry
open Plurisubharmonic Set Filter Function Metric
open scoped Topology ContDiff Classical
open Oka.Second
variable {n m k q : ℕ} {U V Z W K : Set (H n)} {x p : H n} {u v h : H n → ℝ}
    {c b t : ℝ}
open Parametrization Oka.FiniteMap
open Plurisubharmonic.Envelope Poles
variable {f g : H n → WithBot ℝ} {d : H n → ℂ}
open Plurisubharmonic.Strict AnalyticGeometry.Exhaustion
open scoped ComplexConjugate

theorem new_peak {w : H n → ℝ} {r : ℝ}
    (ha : p ∈ K ∩ ball x r) (hs : Strong (K ∩ closedBall x r) w)
    (hm : IsMaxOn (w-v) (K ∩ closedBall x r) p)
    (hh : v p < w p) (hu : ∀ z ∈ K ∩ ball x r, w z ≤ u z)
    (hn : ∀ z ∈ K ∩ ball x r, v z < u z → ¬Contact K v z) :
    ∃ a : H n → ℝ, Counter K v a p := by
  obtain ⟨a,hst,he,hl⟩ := hs.lower p
  refine ⟨a,ha.1,by rw [he]; exact hh,?_,⟨ball x r,isOpen_ball.mem_nhds ha.2,
    hst.mono (inter_subset_inter_right _ ball_subset_closedBall)⟩,?_⟩
  · filter_upwards [isOpen_ball.mem_nhds ha.2] with z hz hzk hne
    rw [he]
    have hu' : w z - v z ≤ w p - v p := hm ⟨hzk,ball_subset_closedBall hz⟩
    linarith [hl z hne]
  · filter_upwards [isOpen_ball.mem_nhds ha.2] with z hz hzk hlt
    refine hn _ ⟨hzk,hz⟩ (hlt.trans_le (le_trans ?_ (hu _ ⟨hzk,hz⟩)))
    by_cases h : z = p
    · rw [h,he]
    exact (hl z h).le

theorem local_step {L : List (Piece n)} (hk : IsCompact K)
    (Hc : Counter K v u x) (hv : LowerSemicontinuousOn v K)
    (hs : Pieces.single L x) (he : ∀ᶠ z in 𝓝 x, z ∈ K ↔ z ∈ Pieces.support L)
    {r : ℝ} (hr : 0 < r) (ho : IsOpen U) (hi : closedBall x r ⊆ U)
    (hf : Psh U f) (hn : ∀ z ∈ U, f z ≤ 0)
    (hp : ∀ z ∈ U, f z = ⊥ ↔ Pieces.single L z)
    (hu : Strong (K ∩ U) u)
    (hc : ∀ z ∈ K ∩ U, v z < u z → ¬Contact K v z)
    (hm : ∀ z ∈ K ∩ U, z ≠ x → u z - v z < u x - v x) :
    ∃ p ∈ ball x r, ¬Pieces.single L p ∧ ∃ w : H n → ℝ, Counter K v w p := by
  have hmax (z) (hz : z ∈ K ∩ U) : u z - v z ≤ u x - v x := by
    by_cases h : z = x
    · rw [h]
    exact (hm z hz h).le
  have ha : K ∩ sphere x r ⊆ K ∩ U :=
    inter_subset_inter_right _ (sphere_subset_closedBall.trans hi)
  have hab : K ∩ closedBall x r ⊆ K ∩ U := inter_subset_inter_right _ hi
  obtain ⟨b,hb,hd,hle⟩ := uniform_drop (hk.inter_right isClosed_sphere)
    ((upper_difference hu.tests (hv.mono inter_subset_left)).mono ha)
    (sub_pos.mpr Hc.high) (fun z hz => hm z (ha hz) (by
      intro h; have : dist z x = r := hz.2; rw [h,dist_self] at this; exact hr.ne this))
  obtain ⟨y,⟨hyk,hyn,hy⟩,hyb⟩ :=
    ((Hc.nearby hv hs he hd).and_eventually (eventually_mem_set.mpr (ball_mem_nhds x hr))).exists
  have hyc : y ∈ closedBall x r := ball_subset_closedBall hyb
  obtain ⟨φ,hφ,hφy,hφu,hφp⟩ :=
    penalty ho hf hn (sub_nonpos.mpr hd.le) (sub_neg.mpr hy) (mt (hp y (hi hyc)).mp hyn)
  have hst := hu.add (hφ.mono inter_subset_right)
  obtain ⟨p,hpk,hmp⟩ :=
    ((upper_difference hst.tests (hv.mono inter_subset_left)).mono hab).exists_isMaxOn
      (show (K ∩ closedBall x r).Nonempty from ⟨y,⟨hyk,hyc⟩⟩) (hk.inter_right isClosed_closedBall)
  have hgp : b < u p + φ p - v p := by
    apply lt_of_lt_of_le _ (hmp ⟨hyk,hyc⟩)
    change b < u y + φ y - v y
    linarith
  have hpU := hab hpk
  have hpb : p ∈ ball x r := by
    apply mem_ball.mpr
    apply (mem_closedBall.mp hpk.2).lt_of_ne
    intro h
    have hle' : u p - v p ≤ b := hle _ ⟨hpk.1,h⟩
    linarith [hφu p hpU.2]
  refine ⟨p,hpb,?_,new_peak (u := u) ⟨hpk.1,hpb⟩ (hst.mono hab) hmp
    (hb.trans hgp |> sub_pos.mp) ?_ ?_⟩
  · intro h
    rw [hφp p ((hp p hpU.2).mpr h)] at hgp
    linarith [hmax p hpU]
  · exact fun z hz => add_le_of_nonpos_right (hφu z (hi (ball_subset_closedBall hz.2)))
  · exact fun z hz => hc _ ⟨hz.1,hi (ball_subset_closedBall hz.2)⟩

end ANNS.ChapterIII.DiskExtension


