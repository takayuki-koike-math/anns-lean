module

public import ANNS.Riemann.AnalyticLevels
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Monotone graph arcs of a real analytic coordinate

Subdivide a compact parameter interval at all critical points of its
nonconstant analytic coordinate and at any prescribed finite set of marks.
For each consecutive pair, the coordinate gives a homeomorphism onto
the closed interval between its endpoint values, in either orientation.
-/

public section

namespace ANNS.Riemann

open Set

variable {S T : Set ℝ} {a b x y u v t : ℝ} {f g : ℝ → ℝ}

/-- Two consecutive marks of a subdivision. -/
structure Consecutive (S : Set ℝ) (x y : ℝ) : Prop where
  left_mem : x ∈ S
  right_mem : y ∈ S
  lt : x < y
  gap : ∀ z ∈ Ioo x y, z ∉ S

theorem Consecutive.finite (hS : S.Finite) :
    {p : ℝ × ℝ | Consecutive S p.1 p.2}.Finite :=
  (hS.prod hS).subset fun _ hp => ⟨hp.left_mem, hp.right_mem⟩

/-- Distinct consecutive pairs have disjoint interiors. -/
theorem Consecutive.ordered (h : Consecutive S x y) (k : Consecutive S u v)
    (hne : (x, y) ≠ (u, v)) : y ≤ u ∨ v ≤ x := by
  rcases lt_trichotomy x u with hxu | rfl | hux
  · exact .inl (le_of_not_gt fun huy => h.gap u ⟨hxu, huy⟩ k.left_mem)
  · exfalso
    apply hne
    have hyv : y ≤ v := le_of_not_gt fun hvy => h.gap v ⟨k.lt, hvy⟩ k.right_mem
    have hvy : v ≤ y := le_of_not_gt fun hyv' => k.gap y ⟨h.lt, hyv'⟩ h.right_mem
    rw [le_antisymm hyv hvy]
  · exact .inr (le_of_not_gt fun hxv => k.gap x ⟨hux, hxv⟩ h.left_mem)

/-- An intersection of distinct subintervals can occur only at a shared endpoint. -/
theorem Consecutive.inter_endpoint (h : Consecutive S x y) (k : Consecutive S u v)
    (hne : (x, y) ≠ (u, v)) (ht : t ∈ Icc x y) (ht' : t ∈ Icc u v) :
    (t = y ∧ t = u) ∨ (t = x ∧ t = v) := by
  rcases h.ordered k hne with h1 | h2
  · exact .inl ⟨le_antisymm ht.2 (h1.trans ht'.1), le_antisymm (ht.2.trans h1) ht'.1⟩
  · exact .inr ⟨le_antisymm (ht'.2.trans h2) ht.1, le_antisymm ht'.2 (h2.trans ht.1)⟩

/-- A finite subdivision containing every critical point of the first coordinate. -/
structure MonotonePartition (f : ℝ → ℝ) (a b : ℝ) (S : Set ℝ) : Prop where
  lt : a < b
  finite : S.Finite
  subset : S ⊆ Icc a b
  left_mem : a ∈ S
  right_mem : b ∈ S
  analytic : AnalyticOnNhd ℝ f (Icc a b)
  critical : ∀ t ∈ Icc a b, deriv f t = 0 → t ∈ S

/-- Refine any given finite set of marks by all critical points and both endpoints. -/
theorem exists_monotone_partition (hf : AnalyticOnNhd ℝ f (Icc a b))
    (hne : ∃ u ∈ Icc a b, ∃ v ∈ Icc a b, f u ≠ f v) (hT : T.Finite) (hsub : T ⊆ Icc a b) :
    ∃ S : Set ℝ, T ⊆ S ∧ MonotonePartition f a b S := by
  have hab : a < b := by
    obtain ⟨u, hu, v, hv, huv⟩ := hne
    apply lt_of_not_ge
    intro hba
    exact huv (congrArg f (le_antisymm (hu.2.trans (hba.trans hv.1))
      (hv.2.trans (hba.trans hu.1))))
  have hcrit := finite_critical_points_of_nonconstant isCompact_Icc isPreconnected_Icc hf hne
  refine ⟨insert a (insert b (T ∪ {t ∈ Icc a b | deriv f t = 0})),
    fun _ ht => .inr (.inr (.inl ht)), hab, ((hT.union hcrit).insert b).insert a, ?_,
    .inl rfl, .inr (.inl rfl), hf, fun _ ht hz => .inr (.inr (.inr ⟨ht, hz⟩))⟩
  rintro z (rfl | rfl | hz | hz)
  · exact left_mem_Icc.mpr hab.le
  · exact right_mem_Icc.mpr hab.le
  · exact hsub hz
  · exact hz.1

namespace MonotonePartition

variable (P : MonotonePartition f a b S)
include P

theorem interval_subset (h : Consecutive S x y) : Icc x y ⊆ Icc a b :=
  Icc_subset_Icc (P.subset h.left_mem).1 (P.subset h.right_mem).2

/-- The last mark no greater than the parameter (excluding the right endpoint)
and its successor give a covering interval, also at the endpoints. -/
theorem cover (ht : t ∈ Icc a b) : ∃ x y, Consecutive S x y ∧ t ∈ Icc x y := by
  obtain ⟨x, hx⟩ := (P.finite.inter_of_left {z | z ≤ t ∧ z < b}).isCompact.exists_isGreatest
    ⟨a, P.left_mem, ht.1, P.lt⟩
  obtain ⟨y, hy⟩ := (P.finite.inter_of_left (Ioi x)).isCompact.exists_isLeast
    ⟨b, P.right_mem, hx.1.2.2⟩
  refine ⟨x, y, ⟨hx.1.1, hy.1.1, hy.1.2, ?_⟩, hx.1.2.1, ?_⟩
  · intro z hz hzs
    exact hz.2.not_ge (hy.2 ⟨hzs, hz.1⟩)
  · apply le_of_not_gt
    intro hyt
    exact (show x < y from hy.1.2).not_ge (hx.2 ⟨hy.1.1, hyt.le, hyt.trans_le ht.2⟩)

theorem union_intervals :
    (⋃ p ∈ {p : ℝ × ℝ | Consecutive S p.1 p.2}, Icc p.1 p.2) = Icc a b := by
  ext z
  constructor
  · intro hz
    obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.mp hz
    exact P.interval_subset hp hzp
  · intro hz
    obtain ⟨x, y, h, hzy⟩ := P.cover hz
    exact mem_iUnion₂.mpr ⟨(x, y), h, hzy⟩

theorem regular (h : Consecutive S x y) (ht : t ∈ Ioo x y) : deriv f t ≠ 0 :=
  fun hz => h.gap t ht (P.critical t (P.interval_subset h (Ioo_subset_Icc_self ht)) hz)

/-- Derivatives can vanish at the endpoints, but not in the interior of an arc. -/
theorem strict (h : Consecutive S x y) :
    StrictMonoOn f (Icc x y) ∨ StrictAntiOn f (Icc x y) := by
  have hc : ContinuousOn f (Icc x y) := P.analytic.continuousOn.mono (P.interval_subset h)
  have hd : ContinuousOn (deriv f) (Ioo x y) :=
    P.analytic.deriv.continuousOn.mono (Ioo_subset_Icc_self.trans (P.interval_subset h))
  by_cases hpos : ∀ z ∈ Ioo x y, 0 < deriv f z
  · left
    apply strictMonoOn_of_deriv_pos (convex_Icc x y) hc
    rwa [interior_Icc]
  · right
    apply strictAntiOn_of_deriv_neg (convex_Icc x y) hc
    rw [interior_Icc]
    push Not at hpos
    obtain ⟨z, hz, hdz⟩ := hpos
    intro w hw
    apply lt_of_not_ge
    intro hdw
    obtain ⟨v, hv, hdv⟩ := isPreconnected_Ioo.intermediate_value hz hw hd
      (show (0 : ℝ) ∈ Icc (deriv f z) (deriv f w) from ⟨hdz, hdw⟩)
    exact P.regular h hv hdv

theorem bijOn (h : Consecutive S x y) : BijOn f (Icc x y) (uIcc (f x) (f y)) := by
  have hc := P.analytic.continuousOn.mono (P.interval_subset h)
  have hx := left_mem_Icc.mpr h.lt.le
  have hy := right_mem_Icc.mpr h.lt.le
  have hsurj : SurjOn f (Icc x y) (uIcc (f x) (f y)) := by
    have hc' : ContinuousOn f (uIcc x y) := by rwa [uIcc_of_le h.lt.le]
    have hsurj := intermediate_value_uIcc hc'
    rw [uIcc_of_le h.lt.le] at hsurj
    exact hsurj
  rcases P.strict h with hm | hm
  · exact ⟨fun _ hz => mem_uIcc.mpr (.inl ⟨hm.monotoneOn hx hz hz.1,
      hm.monotoneOn hz hy hz.2⟩), hm.injOn, hsurj⟩
  · exact ⟨fun _ hz => mem_uIcc.mpr (.inr ⟨hm.antitoneOn hz hy hz.2,
      hm.antitoneOn hx hz hz.1⟩), hm.injOn, hsurj⟩

theorem image (h : Consecutive S x y) :
    f '' Icc x y = uIcc (f x) (f y) := (P.bijOn h).image_eq

/-- The first coordinate identifies the closed parameter interval with the
closed interval between the endpoint values, including decreasing arcs. -/
@[expose] noncomputable def homeomorph (h : Consecutive S x y) :
    Icc x y ≃ₜ uIcc (f x) (f y) := by
  let e := (P.bijOn h).equiv f
  have he : Continuous e :=
    (P.analytic.continuousOn.mono (P.interval_subset h)).domRestrict.codRestrict
      (fun z => (P.bijOn h).mapsTo z.property)
  exact he.homeoOfEquivCompactToT2

@[simp] theorem homeomorph_apply (h : Consecutive S x y) (z : Icc x y) :
    (P.homeomorph h z : ℝ) = f z := rfl

/-- The curve with continuous second coordinate is the graph of a continuous
function on the closed interval between the endpoint values of the first. -/
theorem graph (h : Consecutive S x y) (hg : ContinuousOn g (Icc a b)) :
    ∃ G : uIcc (f x) (f y) → ℝ, Continuous G ∧
      (fun t => (f t, g t)) '' Icc x y =
        range (fun z : uIcc (f x) (f y) => ((z : ℝ), G z)) := by
  let e := P.homeomorph h
  refine ⟨fun z => g (e.symm z), (hg.mono (P.interval_subset h)).domRestrict.comp
    e.symm.continuous, ?_⟩
  ext p
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨e ⟨t, ht⟩, ?_⟩
    exact Prod.ext rfl (congrArg (fun z : Icc x y => g z) (e.symm_apply_apply ⟨t, ht⟩))
  · rintro ⟨z, rfl⟩
    refine ⟨e.symm z, (e.symm z).property, ?_⟩
    exact Prod.ext (congrArg Subtype.val (e.apply_symm_apply z)) rfl

end MonotonePartition
end ANNS.Riemann
