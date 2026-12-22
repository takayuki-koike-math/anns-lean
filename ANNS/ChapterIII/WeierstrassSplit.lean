module

public import ANNS.ChapterIII.SharedSimplices

/-! # Splitting barycentric coordinates along a set of vertices

The mass on the chosen vertices determines the mixing coefficient. Each
normalized component is unique whenever its own coefficient is nonzero.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.Triangulations.WeierstrassLift.Relative

variable {ι : Type}

def mix (a : ℝ) (u v : ι → ℝ) (i : ι) := a * u i + (1-a) * v i

theorem mix_mem {s : Finset ι} {u v : ι → ℝ} {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hu : u ∈ closedFace s) (hv : v ∈ closedFace s) : mix a u v ∈ closedFace s := by
  change a • u + (1 - a) • v ∈ closedFace s
  exact convex_closedFace s hu hv ha.1 (sub_nonneg.mpr ha.2) (by ring)

private theorem normalize_part {s r : Finset ι} {w : ι → ℝ} (hw : Carried w s)
    (hr : r ⊆ s) (hn : r.Nonempty) :
    0 < (∑ i ∈ r, w i) ∧ ∃ u : ι → ℝ, Carried u r ∧
      ∀ i ∈ r, (∑ k ∈ r, w k) * u i = w i := by
  let m := ∑ i ∈ r, w i
  have hm : 0 < m := Finset.sum_pos (fun i hi => hw.2 i (hr hi)) hn
  let u (i : ι) := if i ∈ r then w i / m else 0
  have h (i : ι) (hi : i ∈ r) : u i = w i / m := ite_eq_left hi
  refine ⟨hm,u,⟨⟨?_,?_,?_⟩,?_⟩,?_⟩
  · intro i
    by_cases hi : i ∈ r
    · rw [h i hi]
      exact div_nonneg (hw.1.1 i) hm.le
    exact (show u i = 0 from ite_eq_right hi).ge
  · exact fun _ hi => ite_eq_right hi
  · rw [Finset.sum_congr rfl h,← Finset.sum_div]
    exact div_self hm.ne'
  · intro i hi
    rw [h i hi]
    exact div_pos (hw.2 i (hr hi)) hm
  intro i hi
  change m * u i = w i
  rw [h i hi,mul_comm,div_mul_cancel₀ _ hm.ne']

theorem split_carrier {s : Finset ι} {w : ι → ℝ} (hw : Carried w s) (B : Set ι)
    (hb : (s.filter fun i => i ∈ B).Nonempty) (ho : (s.filter fun i => i ∉ B).Nonempty) :
    ∃ (a : Set.Icc (0 : ℝ) 1) (u v : ι → ℝ),
      Carried u (s.filter fun i => i ∈ B) ∧ Carried v (s.filter fun i => i ∉ B) ∧
      mix a.val u v = w := by
  let r := s.filter fun i => i ∈ B
  let t := s.filter fun i => i ∉ B
  let a := ∑ i ∈ r, w i
  let b := ∑ i ∈ t, w i
  obtain ⟨ha,u,hu,eu⟩ := normalize_part (r := r) hw (Finset.filter_subset _ _) hb
  obtain ⟨hb',v,hv,ev⟩ := normalize_part (r := t) hw (Finset.filter_subset _ _) ho
  have hd : Disjoint r t := Finset.disjoint_left.mpr fun _ hr ht =>
    (Finset.mem_filter.mp ht).2 (Finset.mem_filter.mp hr).2
  have he : r ∪ t = s := by
    ext i
    by_cases hi : i ∈ B <;> simp [r,t,hi]
  have hab : a + b = 1 := by
    unfold a b
    rw [← Finset.sum_union hd,he,hw.1.2.2]
  have hsub : 1 - a = b := by rw [← hab]; ring
  have ha' : a ≤ 1 := by rw [← hab]; exact le_add_of_nonneg_right hb'.le
  refine ⟨⟨a,ha.le,ha'⟩,u,v,hu,hv,?_⟩
  funext i
  change a * u i + (1-a) * v i = w i
  rw [hsub]
  by_cases hr : i ∈ r
  · have ht : i ∉ t := Finset.disjoint_left.mp hd hr
    rw [hv.1.2.1 i ht,mul_zero,add_zero]
    exact eu i hr
  rw [hu.1.2.1 i hr,mul_zero,zero_add]
  by_cases ht : i ∈ t
  · exact ev i ht
  have hs : i ∉ s := by rw [← he]; exact fun hi => (Finset.mem_union.mp hi).elim hr ht
  rw [hv.1.2.1 i ht,mul_zero,hw.1.2.1 i hs]

theorem mix_eq {a b : ℝ} {u v u' v' : ι → ℝ} {s t s' t' : Finset ι} (B : Set ι)
    (hu : u ∈ closedFace s) (hv : v ∈ closedFace t)
    (hu' : u' ∈ closedFace s') (hv' : v' ∈ closedFace t')
    (hs : ∀ i ∈ s, i ∈ B) (ht : ∀ i ∈ t, i ∉ B)
    (hs' : ∀ i ∈ s', i ∈ B) (ht' : ∀ i ∈ t', i ∉ B)
    (he : mix a u v = mix b u' v') :
    a = b ∧ (a ≠ 0 → u = u') ∧ (a ≠ 1 → v = v') := by
  have h (i : ι) : a * u i = b * u' i := by
    by_cases hi : i ∈ B
    · have hz := hv.2.1 i (fun hit => ht i hit hi)
      have hz' := hv'.2.1 i (fun hit => ht' i hit hi)
      simpa only [mix,hz,hz',mul_zero,add_zero] using congrFun he i
    rw [hu.2.1 i (fun his => hi (hs i his)),hu'.2.1 i (fun his => hi (hs' i his)),
      mul_zero,mul_zero]
  have hab : a = b := by
    have hl : u ∈ closedFace (s ∪ s') := closedFace_mono Finset.subset_union_left hu
    have hr : u' ∈ closedFace (s ∪ s') := closedFace_mono Finset.subset_union_right hu'
    have eq : (∑ i ∈ s ∪ s', a * u i) = ∑ i ∈ s ∪ s', b * u' i :=
      Finset.sum_congr rfl (fun i _ => h i)
    rwa [← Finset.mul_sum,← Finset.mul_sum,hl.2.2,hr.2.2,mul_one,mul_one] at eq
  subst b
  refine ⟨rfl,fun ha => funext fun i => mul_left_cancel₀ ha (h i),?_⟩
  intro ha
  funext i
  have hi := congrFun he i
  rw [mix,mix,h i] at hi
  exact mul_left_cancel₀ (sub_ne_zero.mpr ha.symm) (add_left_cancel hi)

end ANNS.ChapterIII.Triangulations.WeierstrassLift.Relative
