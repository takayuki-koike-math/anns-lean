module

public import Oka.CutQuotient

/-! Exactness at the first two terms of the graph sequence for ordinary functions on smooth spaces. Only surjectivity of evaluation remains. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Cut
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein AnalyticSheaf Transfer Montel Summation
variable {X : Type} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X] {A : Functions X} {U L : Opens X}
variable (sm : Smooth A)
variable {s : Coeff A.R U} {k : L ≤ U} {x : Grid → Coeff A.R U}



omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] in
theorem diff_iff {b : Grid → Coeff A.R U} :
    x = (coeffAxis s k).diff b ↔ ∀ i (p : U), Recurs (A.ev p s)
      (fun n => A.ev p (x (i,n))) (fun n => A.ev p (b (i,n))) := by
  have eq (q : Grid) : (coeffAxis s k).diff b q = s * b q - prev b q := rfl
  constructor
  · rintro rfl i p
    exact ⟨by simp [eq,prev],fun n => by simp [eq,prev]⟩
  · intro h
    funext ⟨i,n⟩
    apply A.ext
    intro p
    cases n with
    | zero => simpa [eq,prev] using (h i p).1.symm
    | succ n => simp [eq,prev,(h i p).2 n]

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] in
theorem hol_injective (e : (coeffAxis s k).diff x = 0) : x = 0 := by
  funext ⟨i,n⟩
  apply A.ext
  intro p
  have h : Recurs (A.ev p s) 0 (fun j => A.ev p (x (i,j))) := by
    simpa only [Pi.zero_apply,map_zero,Pi.zero_def] using diff_iff.mp e.symm i p
  rw [Pi.zero_apply,map_zero]
  exact h.unique_zero n

theorem hol_kernel (h : OpenCut A s k) (hx : (hol sm U).rapid x)
    (he : Eval (hol sm L) (coeffAxis s k) x 0) :
    ∃ b, (hol sm U).rapid b ∧ x = (coeffAxis s k).diff b := by
  have hr := (hol_rapid sm _).mp hx
  choose v hv using hol_quotient sm h hr he
  refine ⟨fun p => v p.1 p.2,(hol_rapid sm _).mpr ?_,diff_iff.mpr ?_⟩
  · intro K r hp hl
    let δ := (1-r)/3
    have hd : 0 < δ := by unfold δ; linarith
    have hu : r+δ+δ < 1 := by unfold δ; linarith
    obtain ⟨C,hc,ht,hb⟩ := hr K _ (by positivity) hu
    refine ⟨fun i => C i/δ,fun i => div_nonneg (hc _) hd.le,by simpa using ht.div_const δ,?_⟩
    intro i n p
    rw [hv]
    exact quotient_bound (tail_condition sm h hr he i p.val) hp hd hu (hc i)
      (fun j => hb i j p) n
  · intro i p
    simp only [hv]
    exact quotient_recurs (tail_condition sm h hr he i p)

theorem hol_growth (s : Coeff A.R U) (k : L ≤ U) (hx : (hol sm U).rapid x) :
    (hol sm U).rapid ((coeffAxis s k).diff x) := by
  apply Space.rapid.sub
  · apply hx.map
    · let _ := (hol sm U).metric
      let _ := (holProfile sm U).act
      exact continuous_const_smul s
    · let _ := (hol sm U).real
      intro r a
      change s * (r • a) = r • (s * a)
      rw [hol_real sm,hol_real sm]
      exact A.ext fun p => by simp only [map_mul]; ring
  · apply (hol_rapid sm _).mpr
    intro K r hp hl
    obtain ⟨C,hc,ht,hb⟩ := (hol_rapid sm _).mp hx K r hp hl
    refine ⟨C,hc,ht,fun i n p => ?_⟩
    cases n with
    | zero => simpa [prev] using hc i
    | succ n =>
      simp only [prev,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,pow_succ',mul_assoc]
      exact (mul_le_of_le_one_left (by positivity) hl.le).trans (hb i n p)

theorem hol_vanishes (h : OpenCut A s k) (hx : (hol sm U).rapid x) :
    Eval (hol sm L) (coeffAxis s k) ((coeffAxis s k).diff x) 0 := by
  apply (hol_eval sm h ((hol_rapid sm _).mp (hol_growth sm s k hx))).mpr
  intro i p
  let y := Opens.inclusion k p
  let z := A.ev y s
  obtain ⟨a,ha⟩ := hol_series sm h ((hol_rapid sm _).mp hx) i 0
  have hs := hol_series_ev sm ha p
  simp only [zero_add] at hs
  have he : HasSum (fun n => z^n * A.ev y (prev x (i,n))) (z * A.ev p a) := by
    rw [← hasSum_nat_add_iff' 1]
    simpa only [prev,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,Finset.range_one,
      Finset.sum_singleton,ite_true,map_zero,mul_zero,sub_zero,pow_succ',mul_assoc]
      using hs.mul_left z
  have eq (n : ℕ) : (coeffAxis s k).diff x (i,n) = s * x (i,n) - prev x (i,n) := rfl
  rw [Pi.zero_apply,map_zero]
  have e := (hs.mul_left z).sub he
  rw [sub_self] at e
  refine e.congr_fun ?_
  intro n
  rw [eq,map_sub,map_mul]
  unfold z y
  ring

end Oka.Grauert.Cut
