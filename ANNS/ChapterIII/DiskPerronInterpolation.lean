module

public import ANNS.ChapterIII.DiskPerronContact

/-! # ANNS III.2.88. Boundary barriers and interpolation on the intersection with a closed Euclidean ball. -/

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

variable {r : ℝ}

theorem perron_at_peak (hk : IsCompact K) (hh : LowerSemicontinuousOn h K)
    (hx : x ∈ K) (hu : ∀ z ∈ K, CPS u z) (he : u x = 0)
    (hn : ∀ z ∈ K, z ≠ x → u z < 0) : perron K h x = h x := by
  refine le_antisymm (perron_le hk hh hx) (le_of_forall_lt_imp_le_of_dense ?_)
  intro b hb
  let G (j : ℕ) (z : H n) := (j+1:ℝ) * u z + b
  have hg (j : ℕ) (z) (hz : z ∈ K) : CPS (G j) z :=
    ((hu z hz).mul (show (0:ℝ) < j+1 by positivity)).add (cps_const _ _)
  have hd (z) (hz : z ∈ K) : Antitone (fun j => G j z) := by
    intro i j hij
    have h : u z ≤ 0 := by
      by_cases hz' : z = x
      · rw [hz',he]
      exact (hn z hz hz').le
    exact add_le_add_left (mul_le_mul_of_nonpos_right
      (add_le_add_left (Nat.cast_le.mpr hij) _) h) _
  have hl (z) (hz : z ∈ K) : (⨅ j,Plane.ofReal (G j) z) < (h z : WithBot ℝ) := by
    suffices ∃ j, G j z < h z by
      obtain ⟨j,hj⟩ := this
      exact (ciInf_le (OrderBot.bddBelow _) j).trans_lt (WithBot.coe_lt_coe.mpr hj)
    by_cases hz' : z = x
    · exact ⟨0,by simpa [G,hz',he] using hb⟩
    have hp := neg_pos.mpr (hn z hz hz')
    obtain ⟨j,hj⟩ := exists_nat_gt ((b - h z) / -u z)
    refine ⟨j,?_⟩
    unfold G
    linarith [(div_lt_iff₀ hp).mp hj]
  obtain ⟨j,hj⟩ := compact_monotone hk hh
    (fun i z hz => (hg i z hz).cont.continuousWithinAt) hd hl
  have H : Allowed K h (G j) := fun z hz => ⟨hg j z hz,hj j le_rfl z hz⟩
  simpa [G,he] using H.le_perron hx

theorem perron_boundary (hk : IsCompact K) (hh : LowerSemicontinuousOn h K)
    (hx : x ∈ K) (hc : ∀ z ∈ K, distanceSq p z ≤ r) (he : distanceSq p x = r) :
    perron K h x = h x := by
  apply perron_at_peak (u := fun z => distanceSq p z - distanceSq x z + -r) hk hh hx
  · exact fun z _ => (CPS.of_open isOpen_univ (mem_univ z) (q_difference p x)
      ((q_continuous p).sub (q_continuous x)).continuousOn).add (cps_const _ _)
  · simp [he,q_self]
  intro z hz hne
  linarith [hc _ hz,q_pos hne]

theorem interpolate (hk : IsCompact K) (hh : LowerSemicontinuousOn h K)
    (hu : Tests K u) (hl : ∀ z ∈ K, u z < h z) (hc : ∀ z ∈ K, distanceSq p z ≤ r)
    (ha : ∀ z ∈ K, distanceSq p z < r → AnalyticSetAt K z) :
    ∃ v, Allowed K h v ∧ ∀ z ∈ K, u z < v z := by
  apply compact_below hk hh hk Subset.rfl hu.upper
  apply comparison hk (perron_lower hk hh) hu hh hl
  intro z hz ht
  exact ⟨ha z hz ((hc z hz).lt_of_ne fun he => ht.ne (perron_boundary hk hh hz hc he)),
    perron_no_contact hk hh hz ht⟩

end ANNS.ChapterIII.DiskExtension
