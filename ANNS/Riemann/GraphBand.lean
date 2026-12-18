module

public import ANNS.Riemann.FiniteGluing

/-! # A closed band between two continuous graphs

The standard model is a square if both vertical sides survive. It is a
right triangle if one side collapses, and an isosceles triangle if both
collapse. We use the same parameter rectangle for the region and its
model, so continuity at a collapsed side requires no division by zero.
-/

@[expose] public section
noncomputable section
open Set Function Topology

namespace ANNS.Riemann

/-- The closed strip bounded by two graphs on a closed interval. -/
def Band (a b : ℝ) (f g : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Icc a b ∧ p.2 ∈ Icc (f p.1) (g p.1)}

/-- The two boundary graphs may meet at either endpoint. -/
structure IsGraphBand (a b : ℝ) (f g : ℝ → ℝ) : Prop where
  lt : a < b
  lower : ContinuousOn f (Icc a b)
  upper : ContinuousOn g (Icc a b)
  le : ∀ x ∈ Icc a b, f x ≤ g x
  strict : ∀ x ∈ Ioo a b, f x < g x

theorem sameFibresHomeomorph_apply {D X Y : Type*} [TopologicalSpace D] [CompactSpace D]
    [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]
    (f : C(D, X)) (g : C(D, Y)) (hf : Surjective f) (hg : Surjective g)
    (he : ∀ a b, f a = f b ↔ g a = g b) (z : D) :
    sameFibresHomeomorph f g hf hg he (f z) = g z := by
  have qf : IsQuotientMap f := .of_surjective_continuous hf f.continuous
  have hz : qf.homeomorph (Quotient.mk (Setoid.ker f) z) = f z := rfl
  unfold sameFibresHomeomorph
  rw [← hz, Homeomorph.trans_apply, qf.homeomorph.symm_apply_apply]
  rfl

namespace Band

abbrev Parameters (a b : ℝ) := ↥(Icc a b) × ↥(Icc (0 : ℝ) 1)

/-- Keep the horizontal coordinate. At a collapsed end use the distance
to that end as the corresponding affine upper bound. -/
def height (a b : ℝ) (f g : ℝ → ℝ) (x : ℝ) : ℝ :=
  min (if f a = g a then x - a else b - a) (if f b = g b then b - x else b - a)

def polygon (a b : ℝ) (f g : ℝ → ℝ) : Set (ℝ × ℝ) :=
  Band a b 0 (height a b f g)

theorem continuous_height (a b : ℝ) (f g : ℝ → ℝ) : Continuous (height a b f g) := by
  unfold height
  split_ifs <;> fun_prop

variable {a b x : ℝ} {f g : ℝ → ℝ}

theorem height_square (ha : f a ≠ g a) (hb : f b ≠ g b) :
    height a b f g x = b - a := by simp [height, ha, hb]

theorem height_left (ha : f a = g a) (hb : f b ≠ g b) (hx : x ≤ b) :
    height a b f g x = x - a := by
  simp [height, ha, hb, min_eq_left (show x - a ≤ b - a by linarith)]

theorem height_right (ha : f a ≠ g a) (hb : f b = g b) (hx : a ≤ x) :
    height a b f g x = b - x := by
  simp [height, ha, hb, min_eq_right (show b - x ≤ b - a by linarith)]

theorem height_tent (ha : f a = g a) (hb : f b = g b) :
    height a b f g x = min (x - a) (b - x) := by simp [height, ha, hb]

theorem mem_interior_polygon_iff {p : ℝ × ℝ} :
    p ∈ interior (polygon a b f g) ↔
      p.1 ∈ Ioo a b ∧ p.2 ∈ Ioo 0 (height a b f g p.1) := by
  constructor
  · intro hp
    have hx : Continuous (fun t : ℝ => (t, p.2)) := by fun_prop
    have hy : Continuous (fun t : ℝ => (p.1, t)) := by fun_prop
    rw [← interior_Icc, ← interior_Icc]
    constructor
    · apply interior_mono (s := (fun t => (t, p.2)) ⁻¹' polygon a b f g) (fun _ h => h.1)
      exact preimage_interior_subset_interior_preimage hx hp
    · apply interior_mono (s := (fun t => (p.1, t)) ⁻¹' polygon a b f g) (fun _ h => h.2)
      exact preimage_interior_subset_interior_preimage hy hp
  · intro hp
    let U : Set (ℝ × ℝ) := {q | q.1 ∈ Ioo a b ∧ q.2 ∈ Ioo 0 (height a b f g q.1)}
    have hu : IsOpen U := (isOpen_Ioo.preimage continuous_fst).inter
      ((isOpen_lt continuous_const continuous_snd).inter
        (isOpen_lt continuous_snd ((continuous_height ..).comp continuous_fst)))
    have hsub : U ⊆ polygon a b f g :=
      fun _ h => ⟨Ioo_subset_Icc_self h.1, Ioo_subset_Icc_self h.2⟩
    exact (interior_maximal hsub hu) hp

/-- A fixed interior point suitable as a cone vertex in all four cases. -/
theorem center_mem_interior (hab : a < b) (f g : ℝ → ℝ) :
    ((a + b) / 2, (b - a) / 4) ∈ interior (polygon a b f g) := by
  rw [mem_interior_polygon_iff]
  change (a + b) / 2 ∈ Ioo a b ∧ (b - a) / 4 ∈ Ioo 0 (height a b f g ((a + b) / 2))
  refine ⟨⟨by linarith, by linarith⟩, by linarith, ?_⟩
  unfold height
  split_ifs <;> exact lt_min (by linarith) (by linarith)

theorem convex_polygon (a b : ℝ) (f g : ℝ → ℝ) : Convex ℝ (polygon a b f g) := by
  intro x hx y hy u v hu hv huv
  have ax := hx.1.1
  have bx := hx.1.2
  have ay := hy.1.1
  have by' := hy.1.2
  have hx0 : 0 ≤ x.2 := hx.2.1
  have hy0 : 0 ≤ y.2 := hy.2.1
  have hx1 := le_min_iff.mp hx.2.2
  have hy1 := le_min_iff.mp hy.2.2
  have comb (r s c : ℝ) (hr : r ≤ c) (hs : s ≤ c) : u * r + v * s ≤ c := by
    calc
      _ ≤ u * c + v * c := add_le_add (mul_le_mul_of_nonneg_left hr hu)
        (mul_le_mul_of_nonneg_left hs hv)
      _ = c := by rw [← add_mul, huv, one_mul]
  change (u * x.1 + v * y.1 ∈ Icc a b) ∧
    u * x.2 + v * y.2 ∈ Icc 0 (height a b f g (u * x.1 + v * y.1))
  refine ⟨⟨?_, comb _ _ b bx by'⟩, add_nonneg (mul_nonneg hu hx0) (mul_nonneg hv hy0), ?_⟩
  · calc
      a = u * a + v * a := by rw [← add_mul, huv, one_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left ax hu) (mul_le_mul_of_nonneg_left ay hv)
  · unfold height
    apply le_min
    · have h := comb (x.2 - x.1) (y.2 - y.1) (-a)
      by_cases ha : f a = g a
      · rw [ite_eq_left ha]
        have ux := hx1.1
        have uy := hy1.1
        rw [ite_eq_left ha] at ux uy
        linarith only [h (by linarith only [ux]) (by linarith only [uy])]
      · rw [ite_eq_right ha]
        exact comb _ _ _ (by simpa only [ite_eq_right ha] using hx1.1)
          (by simpa only [ite_eq_right ha] using hy1.1)
    · by_cases hb : f b = g b
      · rw [ite_eq_left hb]
        have ux := hx1.2
        have uy := hy1.2
        rw [ite_eq_left hb] at ux uy
        have h := comb (x.2 + x.1) (y.2 + y.1) b
        linarith only [h (by linarith only [ux]) (by linarith only [uy])]
      · rw [ite_eq_right hb]
        exact comb _ _ _ (by simpa only [ite_eq_right hb] using hx1.2)
          (by simpa only [ite_eq_right hb] using hy1.2)

end Band

namespace IsGraphBand

variable {a b : ℝ} {f g : ℝ → ℝ} (h : IsGraphBand a b f g)

include h in
theorem model : IsGraphBand a b 0 (Band.height a b f g) := by
  refine ⟨h.lt, continuousOn_const, (Band.continuous_height ..).continuousOn, ?_, ?_⟩
  · rintro x ⟨hx, hy⟩
    change 0 ≤ Band.height a b f g x
    unfold Band.height
    split_ifs <;> exact le_min (by linarith) (by linarith)
  · rintro x ⟨hx, hy⟩
    change 0 < Band.height a b f g x
    unfold Band.height
    split_ifs <;> exact lt_min (by linarith) (by linarith)

include h in
theorem collapse_iff (x : ℝ) (hx : x ∈ Icc a b) :
    (0 : ℝ) = Band.height a b f g x ↔ f x = g x := by
  have hab := h.lt
  rcases hx.1.eq_or_lt with ha | ha
  · subst x
    unfold Band.height
    split_ifs <;> simp [min_def, *, hab.not_gt] <;> exact (sub_pos.mpr hab).ne
  rcases hx.2.eq_or_lt with hb | hb
  · subst x
    unfold Band.height
    split_ifs <;> simp [min_def, *] <;> exact (sub_pos.mpr hab).ne
  · have hi : x ∈ Ioo a b := ⟨ha, hb⟩
    exact iff_of_false (ne_of_lt (h.model.strict x hi)) (ne_of_lt (h.strict x hi))

/-- Move a fraction of the way up each vertical segment. -/
def project : C(Band.Parameters a b, ↥(Band a b f g)) := by
  have hm (p : Band.Parameters a b) :
      (p.1.val, f p.1.val + p.2.val * (g p.1.val - f p.1.val)) ∈ Band a b f g := by
    have hd := sub_nonneg.mpr (h.le _ p.1.property)
    refine ⟨p.1.property, le_add_of_nonneg_right (mul_nonneg p.2.property.1 hd), ?_⟩
    have hm := mul_le_mul_of_nonneg_right p.2.property.2 hd
    change f p.1.val + p.2.val * (g p.1.val - f p.1.val) ≤ g p.1.val
    linarith
  refine ⟨fun p => ⟨_, hm p⟩, ?_⟩
  have hf : Continuous (fun p : Band.Parameters a b => f p.1.val) :=
    (continuousOn_iff_continuous_domRestrict.mp h.lower).comp continuous_fst
  have hg : Continuous (fun p : Band.Parameters a b => g p.1.val) :=
    (continuousOn_iff_continuous_domRestrict.mp h.upper).comp continuous_fst
  apply Continuous.subtype_mk
  exact (continuous_subtypeVal.comp continuous_fst).prodMk
    (hf.add ((continuous_subtypeVal.comp continuous_snd).mul (hg.sub hf)))

theorem project_surjective : Surjective h.project := by
  rintro ⟨⟨x, y⟩, hx, hy⟩
  change x ∈ Icc a b at hx
  change y ∈ Icc (f x) (g x) at hy
  obtain ⟨h1, h2⟩ := hy
  rcases (h.le x hx).eq_or_lt with he | ht
  · refine ⟨(⟨x, hx⟩, ⟨0, left_mem_Icc.mpr zero_le_one⟩), Subtype.ext ?_⟩
    change (x, f x + 0 * (g x - f x)) = (x, y)
    exact Prod.ext rfl (show f x + 0 * (g x - f x) = y by linarith)
  · have hd := sub_pos.mpr ht
    have hm : (y - f x) / (g x - f x) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr h1) hd.le, (div_le_iff₀ hd).mpr (by linarith)⟩
    refine ⟨(⟨x, hx⟩, ⟨_, hm⟩), Subtype.ext ?_⟩
    change (x, f x + (y - f x) / (g x - f x) * (g x - f x)) = (x, y)
    rw [div_mul_cancel₀ _ hd.ne', add_sub_cancel]

theorem project_eq_iff (p q : Band.Parameters a b) :
    h.project p = h.project q ↔
      p.1 = q.1 ∧ (f p.1.val = g p.1.val ∨ p.2 = q.2) := by
  obtain ⟨x, t⟩ := p
  obtain ⟨y, s⟩ := q
  rw [Subtype.ext_iff]
  change (x.val, f x.val + t.val * (g x.val - f x.val)) =
      (y.val, f y.val + s.val * (g y.val - f y.val)) ↔
    x = y ∧ (f x.val = g x.val ∨ t = s)
  rw [Prod.mk.injEq, ← Subtype.ext_iff]
  apply and_congr_right
  rintro rfl
  rw [add_right_inj, mul_eq_mul_right_iff, sub_eq_zero, ← Subtype.ext_iff, or_comm, eq_comm (a := g x.val)]

include h in
theorem isCompact : IsCompact (Band a b f g) := by
  apply isCompact_iff_compactSpace.mpr
  exact ⟨h.project_surjective.range_eq ▸ isCompact_range h.project.continuous⟩

include h in
theorem mem_frontier_polygon_iff (p : ℝ × ℝ) :
    p ∈ frontier (Band.polygon a b f g) ↔ p ∈ Band.polygon a b f g ∧
      (p.1 = a ∨ p.1 = b ∨ p.2 = 0 ∨ p.2 = Band.height a b f g p.1) := by
  have hc : IsClosed (Band.polygon a b f g) := h.model.isCompact.isClosed
  rw [hc.frontier_eq, mem_sdiff, Band.mem_interior_polygon_iff]
  apply and_congr_right
  intro hp
  have hx : a ≤ p.1 ∧ p.1 ≤ b := hp.1
  have hy : 0 ≤ p.2 ∧ p.2 ≤ Band.height a b f g p.1 := hp.2
  simp only [mem_Ioo]
  grind

theorem sameFibres (p q : Band.Parameters a b) :
    h.model.project p = h.model.project q ↔ h.project p = h.project q := by
  rw [h.model.project_eq_iff, h.project_eq_iff, Pi.zero_apply, h.collapse_iff _ p.1.property]

/-- The homeomorphism preserves the horizontal coordinate and the fraction
of the way up a vertical segment, including all collapsed segments. -/
def homeomorph : Band.polygon a b f g ≃ₜ Band a b f g :=
  sameFibresHomeomorph h.model.project h.project
    h.model.project_surjective h.project_surjective h.sameFibres

@[simp] theorem homeomorph_project (p : Band.Parameters a b) :
    h.homeomorph (h.model.project p) = h.project p :=
  sameFibresHomeomorph_apply _ _ _ _ _ _

@[simp] theorem homeomorph_fst (p : Band.polygon a b f g) :
    (h.homeomorph p).val.1 = p.val.1 := by
  obtain ⟨q, rfl⟩ := h.model.project_surjective p
  rw [h.homeomorph_project]
  rfl

/-- Both vertical boundary maps are affine, including the degenerate cases. -/
theorem homeomorph_side (p : Band.polygon a b f g) (he : p.val.1 = a ∨ p.val.1 = b) :
    (h.homeomorph p).val.2 = f p.val.1 + (p.val.2 / (b - a)) * (g p.val.1 - f p.val.1) := by
  obtain ⟨⟨x, t⟩, rfl⟩ := h.model.project_surjective p
  rw [h.homeomorph_project]
  change x.val = a ∨ x.val = b at he
  change f x.val + t.val * (g x.val - f x.val) =
    f x.val + ((0 + t.val * (Band.height a b f g x.val - 0)) / (b - a)) *
      (g x.val - f x.val)
  by_cases hz : f x.val = g x.val
  · rw [hz, sub_self, mul_zero, mul_zero]
  have hw : Band.height a b f g x.val = b - a := by
    rcases he with he | he
    · rw [he] at hz ⊢
      simp [Band.height, hz]
    · rw [he] at hz ⊢
      simp [Band.height, hz]
  rw [hw, sub_zero, zero_add, mul_div_cancel_right₀ _ (sub_ne_zero.mpr h.lt.ne')]

def bottom (x : Icc a b) : Band a b f g :=
  ⟨(x.val, f x.val), x.property, le_rfl, h.le _ x.property⟩

def top (x : Icc a b) : Band a b f g :=
  ⟨(x.val, g x.val), x.property, h.le _ x.property, le_rfl⟩

theorem project_zero (x : Icc a b) :
    h.project (x, ⟨0, left_mem_Icc.mpr zero_le_one⟩) = h.bottom x := by
  apply Subtype.ext
  change (x.val, f x.val + 0 * (g x.val - f x.val)) = (x.val, f x.val)
  rw [zero_mul, add_zero]

theorem project_one (x : Icc a b) :
    h.project (x, ⟨1, right_mem_Icc.mpr zero_le_one⟩) = h.top x := by
  apply Subtype.ext
  change (x.val, f x.val + 1 * (g x.val - f x.val)) = (x.val, g x.val)
  rw [one_mul, add_sub_cancel]

/-- The horizontal base goes to the lower graph, point by point. -/
@[simp] theorem homeomorph_bottom (x : Icc a b) :
    h.homeomorph (h.model.bottom x) = h.bottom x := by
  rw [← h.model.project_zero, h.homeomorph_project, h.project_zero]

/-- The piecewise affine upper boundary goes to the upper graph. -/
@[simp] theorem homeomorph_top (x : Icc a b) :
    h.homeomorph (h.model.top x) = h.top x := by
  rw [← h.model.project_one, h.homeomorph_project, h.project_one]

end IsGraphBand
end ANNS.Riemann
