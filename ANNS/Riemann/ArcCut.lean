module

public import ANNS.Riemann.MonotoneArc

/-!
# Cutting a closed set of parameters into arcs and points

A closed subset of a real interval with finite boundary in that interval
is a finite union of nondegenerate closed intervals and remaining points.
An arbitrary finite set of marked parameters is respected by the subdivision.
When one coordinate is analytic and nowhere locally constant along the closed
set, cutting also at the critical points gives continuous graph arcs.
-/

public section

namespace ANNS.Riemann

open Set Filter
open scoped Topology

variable {F S R : Set ℝ} {P : Set (ℝ × ℝ)} {a b x y t : ℝ} {f g : ℝ → ℝ}

/-- The two nearest marks on opposite sides of an unmarked interior point. -/
theorem Consecutive.exists_of_notMem (hS : S.Finite) (ha : a ∈ S) (hb : b ∈ S)
    (ht : t ∈ Icc a b) (hnt : t ∉ S) :
    ∃ x y, Consecutive S x y ∧ Icc x y ⊆ Icc a b ∧ t ∈ Ioo x y := by
  obtain ⟨x, hx⟩ := (hS.inter_of_left (Iic t)).isCompact.exists_isGreatest ⟨a, ha, ht.1⟩
  obtain ⟨y, hy⟩ := (hS.inter_of_left (Ici t)).isCompact.exists_isLeast ⟨b, hb, ht.2⟩
  have hxt : x < t := lt_of_le_of_ne hx.1.2 fun he => hnt (he ▸ hx.1.1)
  have hty : t < y := lt_of_le_of_ne hy.1.2 fun he => hnt (he.symm ▸ hy.1.1)
  refine ⟨x, y, ⟨hx.1.1, hy.1.1, hxt.trans hty, ?_⟩,
    Icc_subset_Icc (hx.2 ⟨ha, ht.1⟩) (hy.2 ⟨hb, ht.2⟩), hxt, hty⟩
  intro z hz hzs
  rcases le_total z t with hzt | htz
  · exact hz.1.not_ge (hx.2 ⟨hzs, hzt⟩)
  · exact hz.2.not_ge (hy.2 ⟨hzs, htz⟩)

/-- A gap avoiding the boundary is either outside the closed set in its
interior, or entirely contained in the closed set, including its endpoints. -/
theorem Consecutive.subset_of_mem_closed (h : Consecutive S x y)
    (hF : IsClosed F) (hf : ∀ z ∈ Ioo x y, z ∈ frontier F → z ∈ S)
    (ht : t ∈ Ioo x y) (htF : t ∈ F) : Icc x y ⊆ F := by
  have hcover : Ioo x y ⊆ interior F ∪ Fᶜ := by
    intro z hz
    by_cases hzF : z ∈ F
    · left
      by_contra hzi
      apply h.gap z hz (hf z hz ?_)
      rw [hF.frontier_eq]
      exact ⟨hzF, hzi⟩
    · exact .inr hzF
  have hd : Disjoint (interior F) Fᶜ :=
    disjoint_left.mpr fun _ hi hn => hn (interior_subset hi)
  have hin : Ioo x y ⊆ interior F :=
    (isPreconnected_Ioo.subset_or_subset isOpen_interior hF.isOpen_compl hd hcover).resolve_right
      fun ho => ho ht htF
  rw [← closure_Ioo h.lt.ne]
  exact closure_minimal (hin.trans interior_subset) hF

/-- A finite family of intervals with endpoint pairs in `P` and residual
points in `R`. The marks `S` lie outside the open interiors of all pieces. -/
structure ArcCut (F S : Set ℝ) (a b : ℝ) (P : Set (ℝ × ℝ)) (R : Set ℝ) : Prop where
  finite : P.Finite
  finite_points : R.Finite
  union_eq : (⋃ p ∈ P, Icc p.1 p.2) ∪ R = F ∩ Icc a b
  disjoint : Disjoint R (⋃ p ∈ P, Icc p.1 p.2)
  lt : ∀ p ∈ P, p.1 < p.2
  gap : ∀ p ∈ P, ∀ z ∈ Ioo p.1 p.2, z ∉ S
  inter_endpoint : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → ∀ z ∈ Icc p.1 p.2, z ∈ Icc q.1 q.2 →
    (z = p.2 ∧ z = q.1) ∨ (z = p.1 ∧ z = q.2)

theorem ArcCut.subset (C : ArcCut F S a b P R) {p : ℝ × ℝ} (hp : p ∈ P) :
    Icc p.1 p.2 ⊆ F ∩ Icc a b := by
  rw [← C.union_eq]
  exact fun _ hz => .inl (mem_iUnion₂.mpr ⟨p, hp, hz⟩)

theorem ArcCut.weaken (C : ArcCut F S a b P R) {T : Set ℝ} (hT : T ⊆ S) :
    ArcCut F T a b P R :=
  ⟨C.finite, C.finite_points, C.union_eq, C.disjoint, C.lt,
    fun p hp z hz hzt => C.gap p hp z hz (hT hzt), C.inter_endpoint⟩

/-- This includes empty or singleton intervals, and marks outside the interval
do not affect the result. No regularity of a parametrization is assumed. -/
theorem exists_arc_cut (hF : IsClosed F) (hfront : (frontier F ∩ Icc a b).Finite)
    (hS : S.Finite) : ∃ P R, ArcCut F S a b P R := by
  let M := insert a (insert b (S ∪ (frontier F ∩ Icc a b)))
  have hM : M.Finite := ((hS.union hfront).insert b).insert a
  let P := {p : ℝ × ℝ | Consecutive M p.1 p.2 ∧ Icc p.1 p.2 ⊆ F ∩ Icc a b}
  let U := ⋃ p ∈ P, Icc p.1 p.2
  have hU : U ⊆ F ∩ Icc a b := by
    intro z hz
    obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.mp hz
    exact hp.2 hzp
  have hres : (F ∩ Icc a b) \ U ⊆ M := by
    rintro z ⟨⟨hzF, hz⟩, hzU⟩
    by_contra hzm
    obtain ⟨x, y, h, hi, hzi⟩ := Consecutive.exists_of_notMem hM (.inl rfl)
      (.inr (.inl rfl)) hz hzm
    have hiF : Icc x y ⊆ F :=
      h.subset_of_mem_closed hF (fun _ hw hwf =>
        .inr (.inr (.inr ⟨hwf, hi (Ioo_subset_Icc_self hw)⟩))) hzi hzF
    exact hzU (mem_iUnion₂.mpr ⟨(x, y), ⟨h, fun _ hw => ⟨hiF hw, hi hw⟩⟩,
      Ioo_subset_Icc_self hzi⟩)
  refine ⟨P, (F ∩ Icc a b) \ U, (Consecutive.finite hM).subset (fun _ hp => hp.1),
    hM.subset hres, ?_, disjoint_left.mpr (fun _ hz => hz.2),
    fun _ hp => hp.1.lt, fun _ hp z hz hzs => hp.1.gap z hz (.inr (.inr (.inl hzs))), ?_⟩
  · exact union_sdiff_cancel hU
  · intro p hp q hq hne z hzp hzq
    exact hp.1.inter_endpoint hq.1 hne hzp hzq

/-- A nondegenerate closed graph arc with first coordinate `f`.
The interval between endpoint values is unordered, so both orientations work. -/
structure IsGraphArc (f g : ℝ → ℝ) (x y : ℝ) : Prop where
  lt : x < y
  regular : ∀ z ∈ Ioo x y, deriv f z ≠ 0
  strict : StrictMonoOn f (Icc x y) ∨ StrictAntiOn f (Icc x y)
  image : f '' Icc x y = uIcc (f x) (f y)
  homeomorph : ∃ e : Icc x y ≃ₜ uIcc (f x) (f y), ∀ z, (e z : ℝ) = f z
  graph : ∃ G : uIcc (f x) (f y) → ℝ, Continuous G ∧
    (fun t => (f t, g t)) '' Icc x y =
      range (fun z : uIcc (f x) (f y) => ((z : ℝ), G z))

/-- Use just the endpoints as marks on an already regular open arc. -/
theorem isGraphArc_of_regular (hxy : x < y) (hf : AnalyticOnNhd ℝ f (Icc x y))
    (hreg : ∀ z ∈ Ioo x y, deriv f z ≠ 0) (hg : ContinuousOn g (Icc x y)) :
    IsGraphArc f g x y := by
  have h : Consecutive {x, y} x y := by
    refine ⟨.inl rfl, .inr rfl, hxy, ?_⟩
    intro z hz hmem
    rcases hmem with hzx | hzy
    · exact hz.1.ne' hzx
    · exact hz.2.ne hzy
  have A : MonotonePartition f x y {x, y} := by
    refine ⟨hxy, (finite_singleton y).insert x, ?_, h.left_mem, h.right_mem, hf, ?_⟩
    · rintro z (rfl | hz)
      · exact left_mem_Icc.mpr hxy.le
      · exact (show z = y from hz).symm ▸ right_mem_Icc.mpr hxy.le
    · intro z hz hdz
      rcases hz.1.eq_or_lt with he | hxz
      · exact .inl he.symm
      rcases hz.2.eq_or_lt with he | hzy
      · exact .inr he
      exact (hreg z ⟨hxz, hzy⟩ hdz).elim
  exact ⟨hxy, hreg, A.strict h, A.image h, ⟨A.homeomorph h, A.homeomorph_apply h⟩, A.graph h hg⟩

/-- Add the critical points to the finite set of marks and apply the monotone
arc theorem only on intervals inside `F`. Neither coordinate is required to be
continuous throughout the gaps of `F`. -/
theorem exists_monotone_arc_cut (hF : IsClosed F) (hfront : (frontier F ∩ Icc a b).Finite)
    (hS : S.Finite) (hf : AnalyticOnNhd ℝ f (F ∩ Icc a b))
    (hne : ∀ t ∈ F ∩ Icc a b, ¬ ∀ᶠ z in 𝓝 t, f z = f t)
    (hg : ContinuousOn g (F ∩ Icc a b)) :
    ∃ P R, ArcCut F S a b P R ∧ ∀ p ∈ P, IsGraphArc f g p.1 p.2 := by
  have hc := finite_critical_points_of_not_locally_constant (isCompact_Icc.inter_left hF) hf hne
  obtain ⟨P, R, C⟩ := exists_arc_cut hF hfront (hS.union hc)
  refine ⟨P, R, C.weaken subset_union_left, ?_⟩
  intro p hp
  have hi := C.subset hp
  refine isGraphArc_of_regular (C.lt p hp) (hf.mono hi) ?_ (hg.mono hi)
  intro z hz hdz
  exact C.gap p hp z hz (.inr ⟨hi (Ioo_subset_Icc_self hz), hdz⟩)

end ANNS.Riemann
