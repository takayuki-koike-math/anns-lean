module

public import ANNSUedaBridge.FlowLower

/-! # ANNS V.3.6. An earliest failure, allowing both boundary seams of a fundamental rectangle. -/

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


open ANNS.ChapterV ANNS.ChapterV.DiscWeights
open ANNS.ChapterIII
open Metric Pseudoconvexity
namespace Data
variable (S : Data) {z w a : ℂ} {n m : ℕ} {U : Set S.Surface} {R L : ℝ}
open Real

theorem first_exit (hu : ‖S.μ‖ = 1) (hR : 0 < R) (h : S.Core U R) (hL : 0 < L)
    (ho : IsOpen U) (hbad : S.Exit U R n z w) :
    ∃ k x y, S.Exit U R k x y ∧ S.First U R L k x y := by
  let B := S.score L n z w
  obtain ⟨N,d,hd,hcut⟩ := S.exit_cutoff hu hR h hL B
  let A := closedBall (0:ℂ) R \ ball 0 d
  let D := Horizontal.rect 0 S.τ.im
  let T := {p : ℕ × ℂ × ℂ | p.2.1 ∈ S.strip ∧ S.Pass U p.1 p.2.1 p.2.2}
  let K := (Iic N ×ˢ (D ×ˢ A)) \ T
  let F := fun p : ℕ × ℂ × ℂ => S.score L p.1 p.2.1 p.2.2
  have kc : IsCompact K :=
    ((finite_Iic N).isCompact.prod ((Horizontal.rect_compact 0 _).prod
      ((isCompact_closedBall (0:ℂ) R).diff isOpen_ball))).diff (S.pass_open ho)
  have embed {m : ℕ} {u v : ℂ} (he : S.Exit U R m u v) (ht : S.score L m u v ≤ B) :
      ∃ p ∈ K, F p = S.score L m u v := by
    obtain ⟨a,b⟩ := hcut he ht
    obtain ⟨x,hx,hf,hs⟩ := he.period L
    have hv : v ∈ A :=
      ⟨by simpa using he.bound,by simpa using b⟩
    exact ⟨(m,x,v),⟨⟨a,hx,hv⟩,fun ht' => hf.fails ht'.2⟩,hs⟩
  obtain ⟨p,hp,hp'⟩ := embed hbad le_rfl
  have hne (u : ℕ × ℂ × ℂ) (hq : u ∈ K) : u.2.2 ≠ 0 :=
    fun he => hq.1.2.2.2 (by rw [he]; exact mem_ball_self hd)
  obtain ⟨q,hq,hm⟩ := kc.exists_isMinOn ⟨p,hp⟩ (show ContinuousOn F K from
    fun u ha => (S.score_cont L u (hne u ha)).continuousWithinAt)
  have hb : S.Row q.2.1 := hq.1.2.1.2
  have hr : ‖q.2.2‖ ≤ R := by simpa using hq.1.2.2.1
  refine ⟨q.1,q.2.1,q.2.2,⟨hb,hne q hq,hr,fun hf => hq.2 ⟨S.row_strip hb,hf⟩⟩,?_⟩
  intro m x y he
  rcases le_total (S.score L m x y) B with hh|hh
  · obtain ⟨u,hu',hs⟩ := embed he hh
    exact (hm hu').trans_eq hs
  exact ((hm hp).trans_eq hp').trans hh

end Data

end
end ANNS.ChapterIV.Suspension
