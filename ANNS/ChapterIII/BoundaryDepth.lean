module

public import ANNS.ChapterIII.SubharmonicTests

/-! # ANNS §2.10. From the negative logarithm of the boundary distance to a continuous exhaustion -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Cartan.Boundary

open ANNS.ChapterII ANNS.ChapterII.Ringed Coherence Set
open ComplexGeometry ComplexGeometry.AnalyticGeometry
open Exhaustion ComplexTangent Plurisubharmonic
open scoped ContDiff Topology
variable {n : ℕ} {Ω : Opens (H n)} {v : H n → ℝ}
variable {M : SheafOfModules.{0} (holomorphicSheaf Ω)}
open Metric Filter Real Comparison
variable {z w : ℂ} {g : ℂ → ℂ} {r ε : ℝ} {x p : H n}
variable {F L D : ℂ → H n}

/-- Distance to the complement in the given norm. On the whole space
    the convention 1 makes the logarithmic potential identically zero. -/
def depth (Ω : Opens (H n)) (x : H n) :=
  if (Ω : Set (H n))ᶜ.Nonempty then infDist x (Ω : Set (H n))ᶜ else 1

def barrier (Ω : Opens (H n)) (x : H n) := -Real.log (depth Ω x)

theorem depth_continuous (Ω : Opens (H n)) : Continuous (depth Ω) := by
  unfold depth
  split
  · exact continuous_infDist_pt _
  · exact continuous_const

theorem depth_pos (i : x ∈ Ω) : 0 < depth Ω x := by
  unfold depth
  split
  · next h =>
    apply (infDist_pos_iff_notMem_closure h).mp
    rw [Ω.isOpen.isClosed_compl.closure_eq]
    exact not_not.mpr i
  · exact one_pos

theorem depth_zero (i : x ∉ Ω) : depth Ω x = 0 := by
  rw [depth,ite_eq_left (show (Ω : Set (H n))ᶜ.Nonempty from ⟨x,i⟩)]
  exact infDist_zero_of_mem i

theorem interior_ball (Ω : Opens (H n)) (x : H n) : ball x (depth Ω x) ⊆ Ω := by
  intro y hy
  by_contra i
  have h := mem_ball.mp hy
  rw [depth,ite_eq_left (show (Ω : Set (H n))ᶜ.Nonempty from ⟨y,i⟩),dist_comm] at h
  exact h.not_ge (infDist_le_dist_of_mem i)

theorem barrier_continuous (Ω : Opens (H n)) : ContinuousOn (barrier Ω) Ω :=
  fun _ hx => (((depth_continuous Ω).continuousAt.log (depth_pos hx).ne').neg).continuousWithinAt

def potential (Ω : Opens (H n)) (x : H n) := max (Strict.square x) (barrier Ω x)

theorem potential_continuous (Ω : Opens (H n)) : ContinuousOn (potential Ω) Ω :=
  (Strict.smooth_square (n := n)).continuous.continuousOn.sup (barrier_continuous Ω)

theorem potential_psh (p : Psh Ω (Plane.ofReal (barrier Ω))) :
    Psh Ω (Plane.ofReal (potential Ω)) := by
  refine ((Strict.strict_square (n := n) (Ω : Set (H n))).psh.max p Ω.isOpen).congr Ω.isOpen ?_
  exact fun x _ => (WithBot.coe_max _ _).symm

theorem potential_levels (Ω : Opens (H n)) : Levels Ω (potential Ω) := by
  intro c
  have e : (Ω : Set (H n)) ∩ {x | potential Ω x ≤ c} =
      {x | Strict.square x ≤ c} ∩ {x | Real.exp (-c) ≤ depth Ω x} := by
    ext x
    constructor
    · rintro ⟨i,l⟩
      obtain ⟨h,k⟩ := max_le_iff.mp (show potential Ω x ≤ c from l)
      exact ⟨h,(Real.le_log_iff_exp_le (depth_pos i)).mp (neg_le.mp k)⟩
    · rintro ⟨h,k⟩
      have t := (Real.exp_pos (-c)).trans_le (show Real.exp (-c) ≤ depth Ω x from k)
      exact ⟨by_contra fun d => t.ne' (depth_zero d),
        max_le h (neg_le.mpr ((Real.le_log_iff_exp_le t).mpr k))⟩
  rw [e]
  apply (isCompact_closedBall (0 : H n) (|c|+1)).of_isClosed_subset
    ((isClosed_le Strict.smooth_square.continuous continuous_const).inter
      (isClosed_le continuous_const (depth_continuous Ω)))
  intro y hy
  rw [mem_closedBall,dist_zero_right]
  have j : FubiniStudy.sq y ≤ c := hy.1
  nlinarith [Mollifier.norm_bound y,le_abs_self c,sq_nonneg (‖y‖-1)]

theorem continuous_exhaustion (p : Psh Ω (Plane.ofReal (barrier Ω))) :
    ContinuousExhaustion Ω :=
  ⟨potential Ω,potential_continuous _,potential_psh p,open_exhausts (potential_levels Ω)⟩

end ANNS.ChapterIII.Cartan.Boundary

