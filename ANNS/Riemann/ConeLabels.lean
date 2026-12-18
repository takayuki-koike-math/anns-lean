module

public import ANNS.Riemann.ConeTriangle

/-! # Barycentric labels of half-edge cones

The three coordinates refer to a face center, an edge midpoint and a
marked endpoint, in this order. The three types of labels are disjoint.
The angle runs from the midpoint to the endpoint.
-/

@[expose] public section
noncomputable section

namespace ANNS.Riemann.ConeTriangle

variable {A B C : Type*}

/-- Three distinct kinds of vertices, even when the underlying types agree. -/
def labels (a : A) (b : B) (c : C) : Fin 3 ↪ (A ⊕ B ⊕ C) where
  toFun := ![Sum.inl a, Sum.inr (Sum.inl b), Sum.inr (Sum.inr c)]
  inj' := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp

@[simp] theorem labels_zero (a : A) (b : B) (c : C) : labels a b c 0 = Sum.inl a := rfl
@[simp] theorem labels_one (a : A) (b : B) (c : C) :
    labels a b c 1 = Sum.inr (Sum.inl b) := rfl
@[simp] theorem labels_two (a : A) (b : B) (c : C) :
    labels a b c 2 = Sum.inr (Sum.inr c) := rfl

variable {a a' : A} {b b' : B} {c c' : C} {w z : Triangle}

theorem labels_same_position {i j : Fin 3} (he : labels a b c i = labels a' b' c' j) :
    i = j := by
  fin_cases i <;> fin_cases j <;> simp_all

theorem labels_match_of_nonzero
    (he : panelCoords (labels a b c) w = panelCoords (labels a' b' c') z)
    (i : Fin 3) (hi : w.val i ≠ 0) :
    labels a b c i = labels a' b' c' i ∧ w.val i = z.val i := by
  obtain ⟨j, hj, h⟩ := ((panelCoords_eq_iff _ _ _ _).mp he).1 i hi
  obtain rfl := labels_same_position hj
  exact ⟨hj.symm, h.symm⟩

theorem panelCoords_labels_support_iff :
    panelCoords (labels a b c) w = panelCoords (labels a' b' c') z ↔
    w = z ∧ (w.val 0 ≠ 0 → a = a') ∧ (w.val 1 ≠ 0 → b = b') ∧ (w.val 2 ≠ 0 → c = c') := by
  constructor
  · intro he
    refine ⟨?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · apply Subtype.ext
      funext i
      by_cases hw : w.val i = 0
      · by_cases hz : z.val i = 0
        · exact hw.trans hz.symm
        · exact (labels_match_of_nonzero he.symm i hz).2.symm
      · exact (labels_match_of_nonzero he i hw).2
    · simpa using (labels_match_of_nonzero he 0 h).1
    · simpa using (labels_match_of_nonzero he 1 h).1
    · simpa using (labels_match_of_nonzero he 2 h).1
  · rintro ⟨rfl, ha, hb, hc⟩
    have hm (i : Fin 3) (hi : w.val i ≠ 0) : labels a b c i = labels a' b' c' i := by
      fin_cases i
      · rw [ha hi]
        rfl
      · rw [hb hi]
        rfl
      · rw [hc hi]
        rfl
    exact (panelCoords_eq_iff _ _ _ _).mpr
      ⟨fun i hi => ⟨i, (hm i hi).symm, rfl⟩, fun i hi => ⟨i, hm i hi, rfl⟩⟩

theorem triangle_eq_iff (w z : Triangle) :
    w = z ↔ radius w = radius z ∧ (radius w ≠ 0 → angle w = angle z) := by
  constructor
  · rintro rfl
    exact ⟨rfl, fun _ => rfl⟩
  · rintro ⟨hr, ha⟩
    have he : angle w = angle z := by
      by_cases h : radius w = 0
      · apply Subtype.ext
        change w.val 2 / radius w = z.val 2 / radius z
        rw [← hr, h, div_zero, div_zero]
      · exact ha h
    exact (panel_radius_angle w).symm.trans
      ((congrArg₂ panel (Subtype.ext hr) he).trans (panel_radius_angle z))

theorem weight_zero_ne_iff (w : Triangle) : w.val 0 ≠ 0 ↔ radius w ≠ 1 := by
  rw [radius_eq]
  constructor <;> intro h e <;> apply h <;> linarith

theorem weight_one_ne_iff (w : Triangle) :
    w.val 1 ≠ 0 ↔ radius w ≠ 0 ∧ angle w ≠ 1 := by
  have he : w.val 1 = radius w * (1 - (angle w).val) := by
    rw [mul_sub, mul_one, radius_mul_angle, radius, add_sub_cancel_right]
  rw [he, mul_ne_zero_iff, sub_ne_zero]
  apply and_congr_right
  intro _
  exact ⟨fun h e => h (congrArg Subtype.val e.symm), fun h e => h (Subtype.ext e.symm)⟩

theorem weight_two_ne_iff (w : Triangle) :
    w.val 2 ≠ 0 ↔ radius w ≠ 0 ∧ angle w ≠ 0 := by
  rw [← radius_mul_angle w, mul_ne_zero_iff]
  apply and_congr_right
  intro _
  exact ⟨fun h e => h (congrArg Subtype.val e), fun h e => h (Subtype.ext e)⟩

/-- Along the circular boundary the face label disappears. At the center
only the face matters. At the two ends of a half-edge, precisely the
appropriate boundary label remains. -/
theorem panelCoords_labels_eq_iff (a a' : A) (b b' : B) (c c' : C) (w z : Triangle) :
    panelCoords (labels a b c) w = panelCoords (labels a' b' c') z ↔
      radius w = radius z ∧ (radius w ≠ 1 → a = a') ∧
      (radius w ≠ 0 → angle w = angle z ∧
        (angle w ≠ 1 → b = b') ∧ (angle w ≠ 0 → c = c')) := by
  rw [panelCoords_labels_support_iff, triangle_eq_iff, weight_zero_ne_iff,
    weight_one_ne_iff, weight_two_ne_iff]
  tauto

end ANNS.Riemann.ConeTriangle
