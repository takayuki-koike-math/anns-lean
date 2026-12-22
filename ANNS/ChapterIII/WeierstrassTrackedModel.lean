module

public import ANNS.ChapterIII.WeierstrassTrackedBuild

/-! # Compact pieces with recoverable ambient and barycentric coordinates -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

open scoped Classical
open Set Topology Filter ANNS.SimplicialStars
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open Triangulations Underlying ComplexTangent CWBridge WeierstrassLift

variable {E X I : Type} [TopologicalSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem tracked_model_cells {f : X → E} (hf : IsEmbedding f)
    (hk : IsCompact (range f)) {R : X → X → Prop} {P : E → E → Prop}
    (hp : ∀ x, Rule (f x) P)
    (h1 : ∀ y z, P y z → y ∈ range f → z ∈ range f)
    (h2 : ∀ x y, P (f x) (f y) → R x y) :
    ∃ κ : Type, ∃ T : Triangulation X κ, Tracked T f ∧ ∀ {x y}, Shared T x y → R x y := by
  obtain ⟨D,hd,ι,T,htr,ht⟩ := build E _ hk P (by
    rintro _ ⟨x,rfl⟩
    exact hp x)
  let j : X → D := fun x => ⟨f x,hd (mem_range_self x)⟩
  have hj : IsEmbedding j :=
    IsEmbedding.of_comp (hf.continuous.subtype_mk _) continuous_subtypeVal hf
  have he : range j = (Subtype.val : D → E) ⁻¹' range f := by
    ext y
    exact ⟨fun ⟨x,h⟩ => ⟨x,congrArg Subtype.val h⟩,fun ⟨x,h⟩ => ⟨x,Subtype.ext h⟩⟩
  have hm : OnFaces T (range j) := by
    rw [he]
    exact ⟨hk.isClosed.preimage continuous_subtypeVal,fun e => h1 _ _ (ht e)⟩
  obtain ⟨U,hu,hU⟩ := htr.restrict hj hm
  exact ⟨_,U,hu,fun {_ _} e => h2 _ _ (ht (hU e))⟩


variable [T2Space X] {C : X → Chart X} {n : ℕ} {K : Set X} {S : I → Set X} {R : X → X → Prop}

theorem tracked_chart_rules (ha : RealAtlas C n) (hk : IsCompact K) (hs : Semianalytic C K)
    (hr : ∀ x ∈ K, ChartRule C x R) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : FiniteDimensional ℝ E)
      (f : X → E) (κ : Type) (T : Triangulation K κ),
      Continuous f ∧ (∀ x ∈ K, Recovered C f x) ∧ Tracked T (f ∘ Subtype.val) ∧ ∀ {x y}, Shared T x y → R x.val y.val := by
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
  refine ⟨E,iE,mE,dE,f,?_⟩
  obtain ⟨κ,T,ht,he'⟩ := tracked_model_cells (R := fun x y : K => R x.val y.val)
    hj.isEmbedding (isCompact_range hc) hp
    (by rw [eq]; exact fun _ _ h => h.1.mp) (fun x y h => h.2 x.val y.val rfl rfl)
  exact ⟨κ,T,hf,he,ht,he'⟩

theorem tracked_atlas_signs (ha : RealAtlas C n) (hk : IsCompact K) (hs : Semianalytic C K)
    (hg : ∀ i, Semianalytic C (S i)) (hl : LocallyFinite S) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : FiniteDimensional ℝ E)
      (f : X → E) (κ : Type) (T : Triangulation K κ),
      Continuous f ∧ (∀ x ∈ K, Recovered C f x) ∧ Tracked T (f ∘ Subtype.val) ∧ ∀ {x y}, Shared T x y →
      ∀ i, (x.val ∈ S i ↔ y.val ∈ S i) := by
  apply tracked_chart_rules (R := fun y z => ∀ i, y ∈ S i ↔ z ∈ S i) ha hk hs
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

theorem tracked_atlas_cells (ha : RealAtlas C n) (hk : IsCompact K) (hs : Semianalytic C K)
    (hg : ∀ i, Semianalytic C (S i)) (hc : ∀ i, IsClosed (S i)) (hl : LocallyFinite S) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : FiniteDimensional ℝ E)
      (f : X → E) (κ : Type) (T : Triangulation K κ),
      Continuous f ∧ (∀ x ∈ K, Recovered C f x) ∧ Tracked T (f ∘ Subtype.val) ∧ Finite T.Vertex ∧ Finite T.complex.faces ∧
      ∀ i, OnFaces T (Subtype.val ⁻¹' S i) := by
  let _ := isCompact_iff_compactSpace.mp hk
  obtain ⟨E,iE,mE,dE,f,κ,T,hf,he,htr,ht⟩ := tracked_atlas_signs ha hk hs hg hl
  exact ⟨E,iE,mE,dE,f,κ,T,hf,he,htr,T.finite_vertices,T.finite_faces,fun i =>
    ⟨(hc i).preimage continuous_subtypeVal,fun e => (ht e i).mp⟩⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
