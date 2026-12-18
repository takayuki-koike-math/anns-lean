module

public import ANNS.Riemann.Drawing
public import ANNS.Riemann.Slab

/-! # Vertical cuts of a finite drawing

Mark the abscissas of all endpoints, crossings and residual points. Within
an open interval between consecutive marks, each arc either stays outside
or crosses the entire interval without meeting any other arc. All results
allow further marks, for instance those coming from another drawing.
-/

@[expose] public section
noncomputable section
namespace ANNS.Riemann
open Set

variable {M : Set ℝ} {a b x y : ℝ}

/-- A closed interval with marked endpoints that meets an open slab
contains the entire closed slab in the horizontal direction. -/
theorem Consecutive.subset_Icc_of_mem {u v : ℝ} (h : Consecutive M a b)
    (hu : u ∈ M) (hv : v ∈ M) (hx : x ∈ Ioo a b) (hx' : x ∈ Icc u v) :
    Icc a b ⊆ Icc u v := by
  refine Icc_subset_Icc (le_of_not_gt fun hau => ?_) (le_of_not_gt fun hvb => ?_)
  · exact h.gap u ⟨hau, hx'.1.trans_lt hx.2⟩ hu
  · exact h.gap v ⟨hx.1.trans_le hx'.2, hvb⟩ hv

/-- The closed slabs inside an interval with marked endpoints cover even
the marks themselves. At its right endpoint we use the slab on the left. -/
theorem Consecutive.cover_Icc_between {u v : ℝ} (hM : M.Finite) (hu : u ∈ M)
    (hv : v ∈ M) (huv : u < v) (hx : x ∈ Icc u v) :
    ∃ a b, Consecutive M a b ∧ Icc a b ⊆ Icc u v ∧ x ∈ Icc a b := by
  obtain ⟨a, ha⟩ := (hM.inter_of_left {z | z ≤ x ∧ z < v}).isCompact.exists_isGreatest
    ⟨u, hu, hx.1, huv⟩
  obtain ⟨b, hb⟩ := (hM.inter_of_left (Ioi a)).isCompact.exists_isLeast
    ⟨v, hv, ha.1.2.2⟩
  refine ⟨a, b, ⟨ha.1.1, hb.1.1, hb.1.2, ?_⟩,
    Icc_subset_Icc (ha.2 ⟨hu, hx.1, huv⟩) (hb.2 ⟨hv, ha.1.2.2⟩), ha.1.2.1, ?_⟩
  · intro t ht hm
    exact ht.2.not_ge (hb.2 ⟨hm, ht.1⟩)
  · exact le_of_not_gt fun hbx =>
      (show a < b from hb.1.2).not_ge (ha.2 ⟨hb.1.1, hbx.le, hbx.trans_le hx.2⟩)

namespace Drawing

variable {S : Set (ℝ × ℝ)} (d : Drawing S)

/-- One choice of the defining function of a graph arc. Its values outside
the interval are immaterial. -/
structure Segment (L : Set (ℝ × ℝ)) where
  left : ℝ
  right : ℝ
  fn : ℝ → ℝ
  lt : left < right
  continuous : ContinuousOn fn (Icc left right)
  eq_graph : L = graphOn left right fn

def segment (L : d.arcs) : Segment L.val := by
  apply Classical.choice
  obtain ⟨l, r, f, hl, hf, he⟩ := d.graph _ L.property
  exact ⟨⟨l, r, f, hl, hf, he⟩⟩

theorem mem_segment_iff (L : d.arcs) :
    (x, y) ∈ L.val ↔ x ∈ Icc (d.segment L).left (d.segment L).right ∧
      y = (d.segment L).fn x := by
  exact Set.ext_iff.mp (d.segment L).eq_graph (x, y)

/-- Abscissas of the two endpoints of each arc, all residual points, and
all intersections between distinct arcs. -/
def cuts : Set ℝ :=
  (range (fun L : d.arcs => (d.segment L).left) ∪
    range (fun L : d.arcs => (d.segment L).right)) ∪
    (Prod.fst '' d.points) ∪
    ⋃ p : {p : d.arcs × d.arcs // p.1 ≠ p.2}, Prod.fst '' (p.val.1.val ∩ p.val.2.val)

theorem finite_cuts : d.cuts.Finite := by
  let _ : Finite d.arcs := finite_coe_iff.mpr d.finite
  refine (((finite_range _).union (finite_range _)).union
    (d.finite_points.image Prod.fst)).union (finite_iUnion fun p => ?_)
  exact (d.meet _ p.val.1.property _ p.val.2.property
    (fun e => p.property (Subtype.ext e))).image Prod.fst

theorem left_mem_cuts (L : d.arcs) : (d.segment L).left ∈ d.cuts :=
  .inl (.inl (.inl ⟨L, rfl⟩))

theorem right_mem_cuts (L : d.arcs) : (d.segment L).right ∈ d.cuts :=
  .inl (.inl (.inr ⟨L, rfl⟩))

theorem point_mem_cuts {z : ℝ × ℝ} (hz : z ∈ d.points) : z.1 ∈ d.cuts :=
  .inl (.inr ⟨z, hz, rfl⟩)

theorem crossing_mem_cuts {L N : d.arcs} (hne : L ≠ N) {z : ℝ × ℝ}
    (hL : z ∈ L.val) (hN : z ∈ N.val) : z.1 ∈ d.cuts :=
  .inr (mem_iUnion.mpr ⟨⟨(L, N), hne⟩, z, ⟨hL, hN⟩, rfl⟩)

/-- The endpoint cuts are independent of the chosen representation of an arc. -/
theorem endpoints_mem_cuts {f : ℝ → ℝ} (hab : a < b)
    (hL : graphOn a b f ∈ d.arcs) : a ∈ d.cuts ∧ b ∈ d.cuts := by
  let L : d.arcs := ⟨graphOn a b f, hL⟩
  have he : Icc a b = Icc (d.segment L).left (d.segment L).right := by
    ext t
    constructor
    · intro ht
      exact ((d.mem_segment_iff L (x := t) (y := f t)).mp ⟨ht, rfl⟩).1
    · intro ht
      exact ((d.mem_segment_iff L (x := t) (y := (d.segment L).fn t)).mpr ⟨ht, rfl⟩).1
  have hl := left_mem_Icc.mpr (d.segment L).lt.le
  have hr := right_mem_Icc.mpr (d.segment L).lt.le
  have ha := left_mem_Icc.mpr hab.le
  have hb := right_mem_Icc.mpr hab.le
  rw [← he] at hl hr
  rw [he] at ha hb
  rw [le_antisymm hl.1 ha.1, le_antisymm hb.2 hr.2]
  exact ⟨d.left_mem_cuts L, d.right_mem_cuts L⟩

/-- Restrict to arcs defined throughout the closed interval, so their
continuous endpoint values remain available when adjacent cells are glued. -/
def active (a b : ℝ) : Set (ℝ → ℝ) :=
  (fun L : d.arcs => (d.segment L).fn) ''
    {L | Icc a b ⊆ Icc (d.segment L).left (d.segment L).right}

theorem finite_active (a b : ℝ) : (d.active a b).Finite := by
  let _ : Finite d.arcs := finite_coe_iff.mpr d.finite
  exact (Set.toFinite _).image _

theorem active_continuous {f : ℝ → ℝ} (hf : f ∈ d.active a b) :
    ContinuousOn f (Icc a b) := by
  obtain ⟨L, hL, rfl⟩ := hf
  exact (d.segment L).continuous.mono hL

/-- Inclusion in the drawing holds even at both ends of the slab. -/
theorem active_subset {f : ℝ → ℝ} (hf : f ∈ d.active a b) (hx : x ∈ Icc a b) :
    (x, f x) ∈ S := by
  obtain ⟨L, hL, rfl⟩ := hf
  exact d.arc_subset L.property ((d.mem_segment_iff L).mpr ⟨hL hx, rfl⟩)

/-- Equality at a single interior value forces equality of the chosen
functions, since two different source arcs would give a marked crossing. -/
theorem active_injective (hsub : d.cuts ⊆ M) (h : Consecutive M a b) (hx : x ∈ Ioo a b) :
    InjOn (fun f : ℝ → ℝ => f x) (d.active a b) := by
  rintro _ ⟨L, hL, rfl⟩ _ ⟨N, hN, rfl⟩ he
  by_cases e : L = N
  · rw [e]
  exfalso
  apply h.gap x hx
  apply hsub
  exact d.crossing_mem_cuts e (z := (x, (d.segment L).fn x))
    ((d.mem_segment_iff L).mpr ⟨hL (Ioo_subset_Icc_self hx), rfl⟩)
    ((d.mem_segment_iff N).mpr ⟨hN (Ioo_subset_Icc_self hx), he⟩)

theorem active_slab (hsub : d.cuts ⊆ M) (h : Consecutive M a b) :
    IsSlab a b (d.active a b) := by
  refine ⟨h.lt, fun _ hf => d.active_continuous hf, ?_⟩
  intro f hf g hg x _ hne t ht he
  exact hne (congrFun (d.active_injective hsub h ht hf hg he) x)

/-- At every unmarked abscissa the active functions give the complete
vertical slice, with no residual points. -/
theorem mem_iff_active (hsub : d.cuts ⊆ M) (h : Consecutive M a b)
    (hx : x ∈ Ioo a b) (y : ℝ) :
    (x, y) ∈ S ↔ ∃ f ∈ d.active a b, f x = y := by
  constructor
  · intro hz
    have hm := d.cover.symm ▸ hz
    rcases hm with ⟨L, hL, hzL⟩ | hp
    · let A : d.arcs := ⟨L, hL⟩
      obtain ⟨hxA, he⟩ := (d.mem_segment_iff A).mp hzL
      have hinc := h.subset_Icc_of_mem (hsub (d.left_mem_cuts A))
        (hsub (d.right_mem_cuts A)) hx hxA
      exact ⟨_, ⟨A, hinc, rfl⟩, he.symm⟩
    · exact (h.gap x hx (hsub (d.point_mem_cuts hp))).elim
  · rintro ⟨f, hf, rfl⟩
    exact d.active_subset hf (Ioo_subset_Icc_self hx)

theorem exists_consecutive (hsub : d.cuts ⊆ M) (hM : M.Finite)
    (hz : (x, y) ∈ S) (hx : x ∉ M) :
    ∃ a b, Consecutive M a b ∧ x ∈ Ioo a b := by
  have hm := d.cover.symm ▸ hz
  rcases hm with ⟨L, hL, hzL⟩ | hp
  · let A : d.arcs := ⟨L, hL⟩
    obtain ⟨a, b, hab, _, hx'⟩ := Consecutive.exists_of_notMem hM
      (hsub (d.left_mem_cuts A)) (hsub (d.right_mem_cuts A))
      ((d.mem_segment_iff A).mp hzL).1 hx
    exact ⟨a, b, hab, hx'⟩
  · exact (hx (hsub (d.point_mem_cuts hp))).elim

/-- Every point on an arc, even at a marked abscissa, is accounted for
by at least one graph on a closed slab. Residual points are kept separately. -/
theorem mem_iff_point_or_active (hsub : d.cuts ⊆ M) (hM : M.Finite) (x y : ℝ) :
    (x, y) ∈ S ↔ (x, y) ∈ d.points ∨
      ∃ a b, Consecutive M a b ∧ x ∈ Icc a b ∧ ∃ f ∈ d.active a b, f x = y := by
  constructor
  · intro hz
    have hm := d.cover.symm ▸ hz
    rcases hm with ⟨L, hL, hzL⟩ | hp
    · let A : d.arcs := ⟨L, hL⟩
      obtain ⟨hx, he⟩ := (d.mem_segment_iff A).mp hzL
      obtain ⟨a, b, h, hinc, hx'⟩ := Consecutive.cover_Icc_between hM
        (hsub (d.left_mem_cuts A)) (hsub (d.right_mem_cuts A)) (d.segment A).lt hx
      exact .inr ⟨a, b, h, hx', _, ⟨A, hinc, rfl⟩, he.symm⟩
    · exact .inl hp
  · rintro (hp | ⟨a, b, _, hx, f, hf, rfl⟩)
    · rw [← d.cover]
      exact .inr hp
    · exact d.active_subset hf hx

include d in
/-- The vertical decomposition, expressed without any choices of arcs. -/
theorem exists_slab_cuts :
    ∃ M : Set ℝ, M.Finite ∧
      (∀ a b, Consecutive M a b → ∃ G : Set (ℝ → ℝ), G.Finite ∧ IsSlab a b G ∧
        ∀ x ∈ Ioo a b, ∀ y, (x, y) ∈ S ↔ ∃ f ∈ G, f x = y) ∧
      ∀ x y, (x, y) ∈ S → x ∉ M → ∃ a b, Consecutive M a b ∧ x ∈ Ioo a b := by
  refine ⟨d.cuts, d.finite_cuts, ?_, fun _ _ => d.exists_consecutive (Subset.refl _) d.finite_cuts⟩
  intro a b h
  exact ⟨d.active a b, d.finite_active a b, d.active_slab (Subset.refl _) h,
    fun _ hx => d.mem_iff_active (Subset.refl _) h hx⟩

end Drawing
end ANNS.Riemann
