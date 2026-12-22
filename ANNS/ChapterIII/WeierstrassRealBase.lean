module

public import ANNS.ChapterIII.OpenMarked
public import ANNS.ChapterIII.AffineArrangement
public import Mathlib.Analysis.Analytic.IsolatedZeros

/-! # Zero tests in one real variable

The local assertion works in any system of real line charts. It also
applies to several real equations at once by using a vector-valued test.
For an open subset of the line, the affine construction supplies the
initial triangulation.
-/

@[expose] public section

open ANNS.SimplicialStars Set Filter Topology TopologicalSpace

namespace ANNS.ChapterIII.Triangulations.WeierstrassLift

variable {X E : Type} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A locally defined analytic zero set in real line charts is closed
and has only finitely many frontier points in any compact subset. -/
theorem real_chart_frontier {S : Set X}
    (h : ∀ x : X, ∃ (e : OpenPartialHomeomorph X ℝ) (f : ℝ → E),
      x ∈ e.source ∧ AnalyticAt ℝ f (e x) ∧
        ∀ᶠ y in 𝓝 x, y ∈ S ↔ f (e y) = 0) :
    IsClosed S ∧ Sparse (frontier S) := by
  have closed : IsClosed S := by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    obtain ⟨e,f,he,hf,eq⟩ := h x
    have hn : f (e x) ≠ 0 := fun hz => hx (eq.self_of_nhds.mpr hz)
    filter_upwards [eq,(e.continuousAt he).eventually (hf.continuousAt.eventually_ne hn)]
      with y hy hny
    exact fun hys => hny (hy.mp hys)
  refine ⟨closed,sparse_of_closed_discrete isClosed_frontier ?_⟩
  rw [isDiscrete_iff_nhdsNE]
  intro x hx
  obtain ⟨e,f,he,hf,eq⟩ := h x
  rcases hf.eventually_eq_zero_or_eventually_ne_zero with hz | hz
  · exfalso
    apply hx.2
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [eq,(e.continuousAt he).eventually hz] with y hy hyz
    exact hy.mpr hyz
  have ht : Tendsto e (𝓝[≠] x) (𝓝[≠] (e x)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(e.continuousAt he).continuousWithinAt,?_⟩
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (e.open_source.mem_nhds he)] with y hy hye
    exact fun hyx => hy (e.injOn hye he hyx)
  rw [inf_principal_eq_bot]
  filter_upwards [ht.eventually hz,eq.filter_mono nhdsWithin_le_nhds] with y hy hyf
  exact fun hys => hy (hyf.mp (closed.frontier_subset hys))

/-- On a triangulable space with real line charts, all the local tests
in a finite family can be accommodated in a single triangulation. -/
theorem real_chart_base [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    {J : Type} [Finite J] (ht : Triangulable X) (S : J → Set X)
    (h : ∀ j, ∀ x : X, ∃ (e : OpenPartialHomeomorph X ℝ) (f : ℝ → E),
      x ∈ e.source ∧ AnalyticAt ℝ f (e x) ∧
        ∀ᶠ y in 𝓝 x, y ∈ S j ↔ f (e y) = 0) :
    ∃ κ : Type, ∃ T : Triangulation X κ, ∀ j, OnFaces T (S j) := by
  have data (j : J) := real_chart_frontier (S := S j) (h j)
  obtain ⟨c,T,_,hT,_⟩ := (marked_of_triangulable ht).adapted (B := S)
    (fun j => (data j).1) (sparse_iUnion fun j => (data j).2)
    (V := fun _ => univ) (fun _ => univ_mem)
  let := c
  exact ⟨_,T.triangulation,fun j => OnFaces.of_subcomplex (hT j)⟩

theorem real_base {J : Type} [Finite J] {U : Set ℝ} (hu : IsOpen U)
    (D : J → ℝ → ℂ) (hd : ∀ j, AnalyticOnNhd ℝ (D j) U) :
    ∃ κ : Type, ∃ T : Triangulation U κ, ∀ j, OnFaces T {x | D j x.val = 0} := by
  let _ : LocallyCompactSpace U := hu.locallyCompactSpace
  refine real_chart_base (E := ℂ) (normed_open hu) (fun j => {x | D j x.val = 0}) ?_
  intro j x
  let _ : Nonempty U := ⟨x⟩
  exact ⟨hu.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val,
    D j,trivial,hd j x.val x.property,Eventually.of_forall fun _ => Iff.rfl⟩

end ANNS.ChapterIII.Triangulations.WeierstrassLift
