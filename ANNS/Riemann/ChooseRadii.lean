module

public import ANNS.Riemann.DiscAtlas
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Interval.Set.Infinite

/-!
# Choosing radii for coordinate discs

Assume each previously chosen circle excludes only finitely many radii in the
next chart. At each step we also avoid the marked points and all intersections
of earlier pairs of circles. This keeps the open cover and rules out triple
intersections. The pair condition R need only hold in the order of selection.
-/

@[expose] public section

open Set

namespace ANNS.Riemann

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]

/-- A choice of radii in the open intervals with regular pairwise intersections,
no marked points on the circles and no triple intersections. -/
structure RegularBoundaryFamily (A : DiscAtlas Y) (s : Fin A.size → ℝ) (P : Set Y)
    (R : DiscChart Y → ℝ → DiscChart Y → ℝ → Prop) : Prop where
  radius_mem : ∀ i, s i ∈ Ioo (A.patch i).radius (2 * (A.patch i).radius)
  avoids : ∀ i, Disjoint ((A.patch i).circle (s i)) P
  pair : ∀ i j, i ≠ j →
    ((A.patch i).circle (s i) ∩ (A.patch j).circle (s j)).Finite ∧
    (R (A.patch i) (s i) (A.patch j) (s j) ∨ R (A.patch j) (s j) (A.patch i) (s i))
  no_triple : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ∀ x,
    x ∈ (A.patch i).circle (s i) → x ∈ (A.patch j).circle (s j) →
    x ∈ (A.patch k).circle (s k) → False

theorem RegularBoundaryFamily.admissible {A : DiscAtlas Y} {s : Fin A.size → ℝ} {P : Set Y}
    {R : DiscChart Y → ℝ → DiscChart Y → ℝ → Prop} (h : RegularBoundaryFamily A s P R) :
    A.Admissible s :=
  fun i => ⟨(h.radius_mem i).1.le, (h.radius_mem i).2.le⟩

/-- A finite set of points excludes at most one radius per point in any fixed chart. -/
theorem DiscChart.exists_radius_avoiding (E : DiscChart Y) (P : Set Y) (hP : P.Finite)
    (bad : Set ℝ) (hbad : bad.Finite) :
    ∃ t ∈ Ioo E.radius (2 * E.radius), t ∉ bad ∧ Disjoint (E.circle t) P := by
  have hlt : E.radius < 2 * E.radius := by
    rw [two_mul]
    exact lt_add_of_pos_right _ E.radius_pos
  obtain ⟨t, ht, h⟩ := (Ioo_infinite hlt).exists_notMem_finite
    (hbad.union (hP.image fun x => dist (E.chart x) E.center))
  refine ⟨t, ht, fun hb => h (Or.inl hb), disjoint_left.mpr fun x hx hp => ?_⟩
  exact h (Or.inr ⟨x, hp, ((E.mem_circle ht.2.le).mp hx).2⟩)

/-- Select all radii by finite induction, given a finite exceptional set for
each ordered pair consisting of an earlier circle and a new chart. -/
theorem choose_regular_radii (A : DiscAtlas Y) (P : Set Y) (hP : P.Finite)
    (R : DiscChart Y → ℝ → DiscChart Y → ℝ → Prop)
    (hR : ∀ (D : DiscChart Y) (r : ℝ), 0 < r → r ≤ 2 * D.radius →
      ∀ (E : DiscChart Y), ∃ bad : Set ℝ, bad.Finite ∧
        ∀ s ∈ Ioo E.radius (2 * E.radius), s ∉ bad →
          (D.circle r ∩ E.circle s).Finite ∧ R D r E s) :
    ∃ s, RegularBoundaryFamily A s P R := by
  classical
  suffices h : ∀ I : Finset (Fin A.size), ∃ s : Fin A.size → ℝ,
      (∀ i ∈ I, s i ∈ Ioo (A.patch i).radius (2 * (A.patch i).radius)) ∧
      (∀ i ∈ I, Disjoint ((A.patch i).circle (s i)) P) ∧
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j →
        ((A.patch i).circle (s i) ∩ (A.patch j).circle (s j)).Finite ∧
        (R (A.patch i) (s i) (A.patch j) (s j) ∨ R (A.patch j) (s j) (A.patch i) (s i))) ∧
      (∀ i ∈ I, ∀ j ∈ I, ∀ k ∈ I, i ≠ j → i ≠ k → j ≠ k → ∀ x,
        x ∈ (A.patch i).circle (s i) → x ∈ (A.patch j).circle (s j) →
        x ∈ (A.patch k).circle (s k) → False) by
    obtain ⟨s, hm, ha, hp, ht⟩ := h Finset.univ
    exact ⟨s, fun i => hm i (Finset.mem_univ _), fun i => ha i (Finset.mem_univ _),
      fun i j => hp i (Finset.mem_univ _) j (Finset.mem_univ _),
      fun i j k => ht i (Finset.mem_univ _) j (Finset.mem_univ _) k (Finset.mem_univ _)⟩
  intro I
  induction I using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | @insert a I ha ih =>
    obtain ⟨s, hmem, hav, hpair, htriple⟩ := ih
    -- The vertices already created by pairs of different circles.
    let V := ⋃ i ∈ I, ⋃ j ∈ I, ⋃ (_ : i ≠ j),
      (A.patch i).circle (s i) ∩ (A.patch j).circle (s j)
    have hV : V.Finite := by
      refine I.finite_toSet.biUnion fun i hi => I.finite_toSet.biUnion fun j hj => ?_
      exact finite_iUnion_of_subsingleton.mpr fun hij => (hpair i hi j hj hij).1
    choose bad hbad hgood using fun i : I =>
      hR (A.patch i) (s i) ((A.patch i).radius_pos.trans (hmem i i.property).1)
        (hmem i i.property).2.le (A.patch a)
    obtain ⟨r, hr, hreg, hdis⟩ := (A.patch a).exists_radius_avoiding
      (P ∪ V) (hP.union hV) (⋃ i, bad i) (finite_iUnion hbad)
    have hnew (i : Fin A.size) (hi : i ∈ I) :=
      hgood ⟨i, hi⟩ r hr (fun h => hreg (mem_iUnion.mpr ⟨⟨i, hi⟩, h⟩))
    have hn (i : Fin A.size) (hi : i ∈ I) (j : Fin A.size) (hj : j ∈ I) (hij : i ≠ j)
        (x : Y) (hx : x ∈ (A.patch a).circle r) (hx' : x ∈ (A.patch i).circle (s i))
        (hx'' : x ∈ (A.patch j).circle (s j)) : False := by
      apply disjoint_left.mp hdis hx
      exact Or.inr (mem_iUnion₂.mpr ⟨i, hi, mem_iUnion₂.mpr ⟨j, hj,
        mem_iUnion.mpr ⟨hij, hx', hx''⟩⟩⟩)
    have hold (i : Fin A.size) (hi : i ∈ I) : Function.update s a r i = s i :=
      Function.update_of_ne (fun e : i = a => ha (e ▸ hi)) _ _
    refine ⟨Function.update s a r, ?_, ?_, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · rw [Function.update_self]
        exact hr
      · rw [hold i hi]
        exact hmem i hi
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · rw [Function.update_self]
        exact hdis.mono_right subset_union_left
      · rw [hold i hi]
        exact hav i hi
    · intro i hi j hj hij
      by_cases hia : i = a
      · subst i
        have hj' := Finset.mem_of_mem_insert_of_ne hj hij.symm
        rw [Function.update_self, hold j hj', inter_comm]
        exact ⟨(hnew j hj').1, Or.inr (hnew j hj').2⟩
      have hi' := Finset.mem_of_mem_insert_of_ne hi hia
      rw [hold i hi']
      rcases Finset.mem_insert.mp hj with rfl | hj'
      · rw [Function.update_self]
        exact ⟨(hnew i hi').1, Or.inl (hnew i hi').2⟩
      · rw [hold j hj']
        exact hpair i hi' j hj' hij
    · intro i hi j hj k hk hij hik hjk x
      by_cases hia : i = a
      · subst i
        have hj' := Finset.mem_of_mem_insert_of_ne hj hij.symm
        have hk' := Finset.mem_of_mem_insert_of_ne hk hik.symm
        rw [Function.update_self, hold j hj', hold k hk']
        exact hn j hj' k hk' hjk x
      have hi' := Finset.mem_of_mem_insert_of_ne hi hia
      rw [hold i hi']
      by_cases hja : j = a
      · subst j
        have hk' := Finset.mem_of_mem_insert_of_ne hk hjk.symm
        rw [Function.update_self, hold k hk']
        exact fun h₁ h₂ h₃ => hn i hi' k hk' hik x h₂ h₁ h₃
      have hj' := Finset.mem_of_mem_insert_of_ne hj hja
      rw [hold j hj']
      rcases Finset.mem_insert.mp hk with rfl | hk'
      · rw [Function.update_self]
        exact fun h₁ h₂ h₃ => hn i hi' j hj' hij x h₃ h₁ h₂
      · rw [hold k hk']
        exact htriple i hi' j hj' k hk' hij hik hjk x

end ANNS.Riemann
