module

public import ANNSUedaBridge.HermanQuotientLocal

/-! # ANNS III.3.11. Gluing the representatives on the strip of prescribed width. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace Herman
open CircleKAM Renormalization CircleDeg1Lift Convergents
variable {V H P Q W : CircleDeg1Liftˣ} {θ α E L M x y z u v t a b : ℝ}
  {n k j i m : ℕ} {p : ℤ}
open Complex
variable {F G J : ℂ → ℂ} {w h ξ ζ : ℂ} {s r R d K C : ℝ}
variable {B : ℂ → ℂ} {A : ℝ ≃o ℝ} {ε : ℝ}
theorem Compatible.exchange_boxes (c : Compatible P B A) (a : PeriodChart P F B r)
    (s : 1 ≤ r) (q : ReturnPair P Q F G (r+100) b d) (e : d ≤ 1/100000)
    (j : Function.Commute (P:CircleDeg1Lift) (Q:CircleDeg1Lift)) (x : ℝ) :
    ∃ J, BoxChart (exchange c.normal j) b x r J := by
  have i : x - ⌈x⌉ ∈ Icc (-1:ℝ) 0 := ⟨by linarith [Int.ceil_lt_add_one x],
    sub_nonpos.mpr (Int.le_ceil x)⟩
  obtain ⟨k,t⟩ := correction_exists i q.shift
  exact ⟨_,(c.exchange_chart a s q e j i (k:=k) t).shift⟩

theorem Prepared.wide (u : Prepared P Q r) (s : 1 ≤ r)
    (j : Function.Commute (P:CircleDeg1Lift) (Q:CircleDeg1Lift)) :
    ∃ A : ℝ ≃o ℝ, ∃ a : Normalizes P A, ∃ J,
      Wide (exchange a j) J (exchange a j:CircleDeg1Lift).translationNumber r := by
  obtain ⟨F,G,b,d,B,A,q,e,p,c⟩ := u
  obtain ⟨J,h⟩ := corridor_of_boxes s (c.exchange_boxes p s q e j)
  exact ⟨A,c.normal,J,h.wide s rfl⟩
end Herman
end
end ANNS.ChapterIII.Dynamics
