module

public import ANNSUedaBridge.FormalIVFiltration
public import Mathlib.RingTheory.Finiteness.Ideal

/-! # ANNS IV.2.14. Generation from successive approximations -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]

theorem coefficients_mem {K : Ideal R} {x : R} {v : ι → R}
    (h : x ∈ K * Ideal.span (range v)) :
    ∃ c : ι → R, (∀ i, c i ∈ K) ∧ ∑ i, c i * v i = x := by
  induction h using Submodule.mul_induction_on' with
  | mem_mul_mem a ha b hb =>
      obtain ⟨c,rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hb
      refine ⟨fun i => a * c i,fun i => K.mul_mem_right _ ha,?_⟩
      rw [Finset.mul_sum]
      simp only [mul_assoc]
  | add a _ b _ pa pb =>
      obtain ⟨c,hc,rfl⟩ := pa
      obtain ⟨e,he,rfl⟩ := pb
      exact ⟨fun i => c i + e i,fun i => K.add_mem (hc i) (he i),
        by simp only [add_mul,Finset.sum_add_distrib]⟩

namespace Filtration

/-- Lift bounded successive corrections to a convergent sequence of coefficient vectors. -/
theorem lift_coefficients (T : Filtration R) (d : ℕ) (x : R) (v : ι → R)
    (step : ∀ (n : ℕ) (c : ι → R), x - ∑ i, c i * v i ∈ T.F n →
      ∃ e : ι → R, (∀ i, e i - c i ∈ T.F (n-d)) ∧
        x - ∑ i, e i * v i ∈ T.F (n+1)) :
    x ∈ Ideal.span (range v) := by
  let A (n : ℕ) := {c : ι → R // x - ∑ i, c i * v i ∈ T.F n}
  have hs : ∀ (n : ℕ) (c : A n), ∃ e : A (n+1), ∀ i, e.val i - c.val i ∈ T.F (n-d) := by
    intro n c
    obtain ⟨e,he,he'⟩ := step n c.val c.property
    exact ⟨⟨e,he'⟩,he⟩
  let c : ∀ n, A n :=
    Nat.rec (motive := A) ⟨0,by rw [T.zero]; exact Submodule.mem_top⟩
      (fun n z => (hs n z).choose)
  have hc (n : ℕ) (i : ι) : (c (n+1)).val i - (c n).val i ∈ T.F (n-d) :=
    (hs n (c n)).choose_spec i
  choose u hu using fun i => T.delayed d (fun n => (c n).val i) (fun n => hc n i)
  refine Ideal.mem_span_range_iff_exists_fun.mpr ⟨u,sub_eq_zero.mp (T.sep _ ?_)⟩
  intro n
  have hmem : ∑ i, ((c (n+d)).val i - u i) * v i ∈ T.F n :=
    sum_mem fun i _ => (T.F n).mul_mem_right _ (hu i n)
  simp only [sub_mul, Finset.sum_sub_distrib] at hmem
  have ha : x - ∑ i, (c (n+d)).val i * v i ∈ T.F n :=
    T.mono (Nat.le_add_right n d) (c (n+d)).property
  have h := (T.F n).neg_mem ((T.F n).add_mem ha hmem)
  rwa [sub_add_sub_cancel, neg_sub] at h

/-- Finitely many proposed generators suffice when the correction in degree n
can be made with coefficients of order at least n−d, for one fixed d. -/
theorem generate (T : Filtration R) {N L : Ideal R}
    (fg : N.FG) (sub : N ≤ L) (d : ℕ)
    (step : ∀ n, L ⊓ T.F n ≤ T.F (n-d) * N ⊔ T.F (n+1)) :
    L ≤ N := by
  obtain ⟨r,v,rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.mp fg
  intro x hx
  refine T.lift_coefficients d x v ?_
  intro n c hc
  have hcv : ∑ i, c i * v i ∈ L :=
    sub (Ideal.mem_span_range_iff_exists_fun.mpr ⟨c,rfl⟩)
  obtain ⟨y,hy,z,hz,he⟩ := Submodule.mem_sup.mp (step n ⟨L.sub_mem hx hcv,hc⟩)
  obtain ⟨e,he',rfl⟩ := coefficients_mem (v := v) hy
  refine ⟨fun i => c i + e i,fun i => by simpa only [add_sub_cancel_left] using he' i,?_⟩
  simp only [add_mul, Finset.sum_add_distrib]
  rw [← sub_sub, ← he, add_sub_cancel_left]
  exact hz

end Filtration

end ANNS.ChapterIV.SteinLimit
