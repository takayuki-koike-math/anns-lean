module

public import ANNS.ChapterIII.WeierstrassCompactModels
public import ANNS.ChapterIII.WeierstrassFiniteCoordinates

/-! # Compact semianalytic subsets of a real analytic atlas without an ambient embedding -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

open scoped Classical
open Set Topology Filter ANNS.SimplicialStars
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open Triangulations Underlying ComplexTangent CWBridge WeierstrassLift

variable {X I : Type} [TopologicalSpace X] [T2Space X] {C : X → Chart X}
    {n : ℕ} {K : Set X} {S : I → Set X} {R : X → X → Prop}

theorem compact_chart_rules (ha : RealAtlas C n) (hk : IsCompact K) (hs : Semianalytic C K)
    (hr : ∀ x ∈ K, ChartRule C x R) :
    ∃ κ : Type, ∃ T : Triangulation K κ, ∀ {x y}, Shared T x y → R x.val y.val := by
  obtain ⟨E,iE,mE,dE,f,hf,he⟩ := compact_coordinates ha hk
  let j : K → E := fun x => f x.val
  let _ := isCompact_iff_compactSpace.mp hk
  have hi : Function.Injective j :=
    fun x _ hxy => Subtype.ext ((he _ x.property).injective hxy)
  have hc : Continuous j := hf.comp continuous_subtypeVal
  have hj := hc.isClosedEmbedding hi
  let P (y z : E) := (y ∈ f '' K ↔ z ∈ f '' K) ∧
      ∀ a b, f a = y → f b = z → R a b
  have hp (x : K) : Rule (j x) P :=
    (he _ x.property).push (ha.2.1 _) (hr _ x.property) (hs.chart_rule ha _)
  have eq : range j = f '' K := by
    ext y
    exact ⟨fun ⟨x,h⟩ => ⟨_,x.property,h⟩,fun ⟨x,hx,h⟩ => ⟨⟨x,hx⟩,h⟩⟩
  exact compact_model_cells (R := fun x y : K => R x.val y.val)
    hj.isEmbedding (isCompact_range hc) hp
    (by rw [eq]; exact fun _ _ h => h.1.mp) (fun x y h => h.2 x.val y.val rfl rfl)

theorem compact_atlas_signs (ha : RealAtlas C n) (hk : IsCompact K) (hs : Semianalytic C K)
    (hg : ∀ i, Semianalytic C (S i)) (hl : LocallyFinite S) :
    ∃ κ : Type, ∃ T : Triangulation K κ, ∀ {x y}, Shared T x y →
      ∀ i, (x.val ∈ S i ↔ y.val ∈ S i) := by
  apply compact_chart_rules (R := fun y z => ∀ i, y ∈ S i ↔ z ∈ S i) ha hk hs
  intro x _
  obtain ⟨J,t,g,D,hg',hd,he⟩ := semianalytic_family hg hl x
  let e := (C x).e
  have hx : x ∈ e.source := ha.2.1 x
  refine ⟨J,t,g,e.target ∩ e.symm ⁻¹' D,hg',
    inter_mem (e.open_target.mem_nhds (e.map_source hx)) (e.tendsto_symm hx hd),?_⟩
  intro y hy z hz h
  apply he _ hy.2 _ hz.2
  intro j
  change MatchSign (g j (e (e.symm y))) (g j (e (e.symm z)))
  rw [e.right_inv hy.1,e.right_inv hz.1]
  exact h j

theorem compact_atlas_cells (ha : RealAtlas C n) (hk : IsCompact K) (hs : Semianalytic C K)
    (hg : ∀ i, Semianalytic C (S i)) (hc : ∀ i, IsClosed (S i)) (hl : LocallyFinite S) :
    ∃ κ : Type, ∃ T : Triangulation K κ, Finite T.Vertex ∧ Finite T.complex.faces ∧
      ∀ i, OnFaces T (Subtype.val ⁻¹' S i) := by
  let _ := isCompact_iff_compactSpace.mp hk
  obtain ⟨κ,T,ht⟩ := compact_atlas_signs ha hk hs hg hl
  exact ⟨κ,T,T.finite_vertices,T.finite_faces,fun i =>
    ⟨(hc i).preimage continuous_subtypeVal,fun e => (ht e i).mp⟩⟩

omit [T2Space X] in
theorem semianalytic_univ (C : X → Chart X) : Semianalytic C univ :=
  fun _ => ⟨Unit,inferInstance,fun _ _ => 0,univ,fun _ => analyticAt_const,univ_mem,
    fun _ _ _ _ _ => Iff.rfl⟩

theorem real_zero_compact [CompactSpace X] [Finite I] (ha : RealAtlas C n)
    (hs : ∀ i, RealZero C (S i)) :
    ∃ c : CWComplex (univ : Set X), letI := c
      Nonempty (Cells.Structure X) ∧ ∀ i, Adapted (S i) := by
  obtain ⟨κ,T,_,_,ht⟩ := compact_atlas_cells ha isCompact_univ (semianalytic_univ _)
    (fun i => semianalytic_zero (hs i)) (fun i => realZero_closed ha.2.1 (hs i))
    (locallyFinite_of_finite S)
  let e : X ≃ₜ ↥(univ : Set X) := (Homeomorph.Set.univ _).symm
  let U := along e T
  have hu (i) : OnFaces U (S i) := (ht i).preimage e
  exact ⟨complex U,⟨structureOf U⟩,fun i => (hu i).adapted⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
