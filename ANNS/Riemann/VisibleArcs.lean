module

public import ANNS.Riemann.Drawing
public import ANNS.Riemann.SlicingDirection
public import ANNS.Riemann.DiscPieces

/-!
# Drawing the visible boundary arcs in one chart

Clip each parameter circle to the chosen closed coordinate disc. All but
finitely many parameters of this closed set belong to monotone graph arcs.
In one common shear the resulting finite graph family has finite crossings.
-/

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Topology Manifold ContDiff
namespace ANNS.Riemann

def ArcCut.drawing {F T R : Set ℝ} {P : Set (ℝ × ℝ)} {a b : ℝ}
    (cut : ArcCut F T a b P R) (f : ℝ → ℝ × ℝ)
    (hgraph : ∀ p ∈ P, IsGraphSegment (f '' Icc p.1 p.2))
    (hinj : InjOn f (F ∩ Ioc a b)) :
    Drawing (f '' (F ∩ Icc a b)) where
  arcs := (fun p : ℝ × ℝ => f '' Icc p.1 p.2) '' P
  points := f '' R
  finite := cut.finite.image _
  finite_points := cut.finite_points.image _
  graph := by
    rintro _ ⟨p,hp,rfl⟩
    exact hgraph p hp
  meet := by
    rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ hne
    have hn : p ≠ q := by intro h; subst q; exact hne rfl
    apply (show ({f a, f p.1, f p.2} : Set (ℝ × ℝ)).Finite from
      ((finite_singleton _).insert _).insert _).subset
    rintro z ⟨⟨x,hx,rfl⟩,⟨y,hy,hxy⟩⟩
    obtain ⟨hxF,hax,hxb⟩ := cut.subset hp hx
    obtain ⟨hyF,hay,hyb⟩ := cut.subset hq hy
    rcases hax.eq_or_lt with e | hax
    · exact .inl (congrArg f e.symm)
    rcases hay.eq_or_lt with e | hay
    · exact .inl (hxy.symm.trans (congrArg f e.symm))
    have he : y = x := hinj ⟨hyF,hay,hyb⟩ ⟨hxF,hax,hxb⟩ hxy
    subst y
    rcases cut.inter_endpoint p hp q hq hn x hx hy with h | h
    · exact .inr (.inr (congrArg f h.1))
    · exact .inr (.inl (congrArg f h.1))
  cover := by
    rw [← cut.union_eq, image_union]
    congr 1
    ext y
    constructor
    · rintro ⟨_,⟨p,hp,rfl⟩,t,ht,rfl⟩
      exact ⟨t,mem_iUnion₂.mpr ⟨p,hp,ht⟩,rfl⟩
    · rintro ⟨t,ht,rfl⟩
      obtain ⟨p,hp,h⟩ := mem_iUnion₂.mp ht
      exact ⟨_,⟨p,hp,rfl⟩,t,h,rfl⟩

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
namespace DiscChart
variable (D E : DiscChart Y) {r s : ℝ}

def plane (E : DiscChart Y) (k : ℝ) (x : Y) := shear k (E.chart x)

theorem plane_inj (k : ℝ) : InjOn (E.plane k) E.chart.source :=
  fun _ hx _ hy e => E.chart.injOn hx hy ((shear k).injective e)

theorem finite_clipped_frontier [T2Space Y] (hr : 0 < r) (h : r ≤ 2 * D.radius)
    (hs : s ≤ 2 * E.radius)
    (hint : (D.circle r ∩ E.circle s).Finite ∨ D.circle r ⊆ E.closedDisc s) :
    (frontier (D.traceCircle r ⁻¹' E.closedDisc s) ∩ Icc (-Real.pi) Real.pi).Finite := by
  rcases hint with hi | hi
  · apply (D.finite_marked_angles hr h hi).subset
    rintro t ⟨ht,ht'⟩
    have hz := (D.continuous_trace hr h).frontier_preimage_subset (E.closedDisc s) ht
    rw [E.frontier_closedDisc hs] at hz
    exact ⟨ht', D.trace_mem hr t, hz⟩
  · have he : D.traceCircle r ⁻¹' E.closedDisc s = univ :=
      eq_univ_of_forall fun t => hi (D.trace_mem hr t)
    simp [he]

theorem visible_drawing [T2Space Y] [IsManifold 𝓘(ℂ) ∞ Y]
    (hr : 0 < r) (h : r ≤ 2 * D.radius) (hs : s ≤ 2 * E.radius)
    (hint : (D.circle r ∩ E.circle s).Finite ∨ D.circle r ⊆ E.closedDisc s)
    {k : ℝ} (hk : GoodSlope D r E k) :
    Nonempty (Drawing (E.plane k '' (D.circle r ∩ E.closedDisc s))) := by
  let F := D.traceCircle r ⁻¹' E.closedDisc s
  let f := abscissa k ∘ D.inChart E r
  let g := fun t => (D.inChart E r t).im
  let u := E.plane k ∘ D.traceCircle r
  have hF : IsClosed F := (E.isCompact_closedDisc hs).isClosed.preimage (D.continuous_trace hr h)
  have hsub : F ∩ Icc (-Real.pi) Real.pi ⊆ D.angles E r := by
    rintro t ⟨ht,ht'⟩
    obtain ⟨hm,hb⟩ := (E.mem_closedDisc hs).mp ht
    exact ⟨ht', (E.mem_closedDisc le_rfl).mpr ⟨hm,hb.trans hs⟩⟩
  have ha := (D.analytic_inChart_angles E hr h).mono hsub
  have hf : AnalyticOnNhd ℝ f (F ∩ Icc (-Real.pi) Real.pi) :=
    fun t ht => analytic_abscissa k (ha t ht)
  have hg : ContinuousOn g (F ∩ Icc (-Real.pi) Real.pi) :=
    Complex.imCLM.continuous.comp_continuousOn ha.continuousOn
  obtain ⟨P,R,cut,hgraph⟩ := exists_monotone_arc_cut hF
    (D.finite_clipped_frontier E hr h hs hint) (finite_empty) hf
    (fun t ht hc => hk ⟨t,hsub ht,hc⟩) hg
  have hinj : InjOn u (F ∩ Ioc (-Real.pi) Real.pi) := by
    rintro a ⟨ha1,ha2⟩ b ⟨hb1,hb2⟩ he
    exact D.injOn_trace hr h ha2 hb2 (E.plane_inj k (E.closedDisc_subset_source hs ha1)
      (E.closedDisc_subset_source hs hb1) he)
  have he : u '' (F ∩ Icc (-Real.pi) Real.pi) =
      E.plane k '' (D.circle r ∩ E.closedDisc s) := by
    ext z
    constructor
    · rintro ⟨t,⟨ht,_⟩,rfl⟩
      exact ⟨_, ⟨D.trace_mem hr t, ht⟩, rfl⟩
    · rintro ⟨x,⟨hx,hx'⟩,rfl⟩
      obtain ⟨t,ht,rfl⟩ := D.parametrize hx
      exact ⟨t,⟨hx',ht⟩,rfl⟩
  rw [← he]
  exact ⟨cut.drawing u (fun p hp => (hgraph p hp).isGraphSegment) hinj⟩

end DiscChart

namespace DiscAtlas
variable (A : DiscAtlas Y) {s : Fin A.size → ℝ} {P : Set Y}

/-- A single direction simultaneously resolves every boundary circle in
the closed disc at i, including the boundary of that very disc. -/
theorem boundary_drawing [T2Space Y] [IsManifold 𝓘(ℂ) ∞ Y]
    (hr : RegularBoundaryFamily A s P DiscChart.RegularCrossing) (i : Fin A.size) :
    ∃ k, Nonempty (Drawing ((A.patch i).plane k ''
      (A.boundaries s ∩ (A.patch i).closedDisc (s i)))) := by
  have hs := hr.admissible
  obtain ⟨k, hk⟩ := A.exists_common_direction hs (A.patch i)
  let T := fun j => (A.patch i).plane k '' ((A.patch j).circle (s j) ∩
    (A.patch i).closedDisc (s i))
  have hex (j : Fin A.size) : Nonempty (Drawing (T j)) := by
    apply (A.patch j).visible_drawing (A.patch i) (A.radius_pos hs j) (hs j).2 (hs i).2 _ (hk j)
    by_cases hji : j = i
    · subst j; exact .inr ((A.patch i).circle_subset_closedDisc (s i))
    exact .inl (hr.pair j i hji).1
  have hpair (j l : Fin A.size) (hne : j ≠ l) : (T j ∩ T l).Finite := by
    apply ((hr.pair j l hne).1.image ((A.patch i).plane k)).subset
    rintro z ⟨⟨x,⟨hx,hx'⟩,rfl⟩,⟨y,⟨hy,hy'⟩,he⟩⟩
    have hin := (A.patch i).closedDisc_subset_source (hs i).2
    have e := (A.patch i).plane_inj k (hin hy') (hin hx') he
    subst y
    exact ⟨x,⟨hx,hy⟩,rfl⟩
  refine ⟨k, ?_⟩
  rw [boundaries, iUnion_inter, image_iUnion]
  exact ⟨Drawing.combine (fun j => (hex j).some) hpair⟩

end DiscAtlas
end ANNS.Riemann
