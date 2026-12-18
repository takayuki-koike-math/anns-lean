module

public import Oka.EulerBound

/-! Successive ranks cancel in the alternating sum, leaving a single boundary rank at the left end. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Perfect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing StalkModule
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {U V W T O : Opens Y} {p : Y} {I J K : Type} {n : ℕ}
variable {C : Tower S} {h : ℕ → Y → ℕ} {m : ℕ}

variable {D c} {P : Columns (C.X n) U J}

theorem LocalTail.bounded (t : LocalTail C O n P) : ∃ m, Bounded C m := by
  induction t with
  | top n h => exact ⟨n,h⟩
  | cons _ _ ih => exact ih

theorem local_formula (w : AllDegrees D c C O h)
    {P : Columns (C.X (n+1)) U J} {Q : Columns (C.X n) V P.I} {i : V ≤ U}
    (s : LocalFrame (C.before n) (C.d n) P i Q) (t : LocalTail C O (n+1) P)
    (hp : p ∈ V) :
    h n p + rowRank D Q.m p + rowRank D P.m p = Fintype.card P.I := by
  obtain ⟨fJ⟩ := t.finite
  let _ := StalkRing.ring D p
  have e : Presents (cochains D c C p) n ⊥ (matrix D Q.m hp) (matrix D P.m (i hp)) :=
    ⟨_,_,rfl,rfl,s.step D c hp,t.ready D c (i hp)⟩
  rw [rowRank_on D Q.m hp,rowRank_on D P.m (i hp),← rank,← rank (LocalRank.evaluated D P.m _)]
  exact w n p (t.le (i hp)) e (evaluation D Q.m hp) (evaluation D P.m (i hp))

theorem LocalTail.sum (t : LocalTail C O n P) (w : AllDegrees D c C O h) :
    ∃ z : ℤ, ∀ p ∈ U, alternating h n p + (rowRank D P.m p : ℤ) = z := by
  induction t with
  | top n hb =>
    refine ⟨0,fun p hp => ?_⟩
    rw [alternating_zero (AllDegrees.vanish w hb hp),zero_add]
    have h₀ : rowRank D (initial (C.X n) O).m p = 0 := by
      rw [rowRank_on D _ hp,← rank]
      exact Module.finrank_zero_of_subsingleton
    rw [h₀,Nat.cast_zero]
  | @cons n U V J P i Q s t ih =>
    obtain ⟨z,hz⟩ := ih
    obtain ⟨m,hb⟩ := t.bounded
    refine ⟨(Fintype.card P.I : ℤ) - z,fun p hp => ?_⟩
    have r := local_formula w s t hp
    have e := hz p (i hp)
    have a := alternating_step (AllDegrees.vanish w hb (t.le (i hp))) n
    omega
end Oka.Grauert.Perfect
