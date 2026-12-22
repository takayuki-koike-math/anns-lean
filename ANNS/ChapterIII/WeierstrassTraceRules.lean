module

public import ANNS.ChapterIII.WeierstrassCompactAtlas
public import ANNS.ChapterIII.WeierstrassSeparated

/-! # Common subdivisions of compact interfaces detected by analytic signs -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

open scoped Classical
open Set Topology Filter ANNS.SimplicialStars
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open Triangulations Underlying ComplexTangent CWBridge WeierstrassLift

open Relative

variable {X I J : Type} [TopologicalSpace X] [T2Space X] {C : X → Chart X}
    {n : ℕ} {M : Set X} {A : I → Set M} {K : J → Set X} {ι : J → Type}

/-- Only a relative membership test on the interface is required. -/
def TraceRule (C : X → Chart X) (M : Set X) (A : Set M) : Prop :=
  ∀ x ∈ M, ChartRule C x (fun y z => ∀ u v : M, u.val = y → v.val = z → (u ∈ A ↔ v ∈ A))

omit [T2Space X] in
theorem trace_rule_of_preimage (ha : RealAtlas C n) {B : Set X} (hb : Semianalytic C B) :
    TraceRule C M (Subtype.val ⁻¹' B) := by
  intro x _
  refine Rule.imp (hb.chart_rule ha x) ?_
  rintro y z e u v hu hv
  change u.val ∈ B ↔ v.val ∈ B
  rwa [hu,hv]

theorem common_compact_cells [Finite I] (ha : RealAtlas C n) (hm : IsCompact M)
    (hs : Semianalytic C M) (hc : ∀ i, IsClosed (A i)) (ht : ∀ i, TraceRule C M (A i)) :
    ∃ κ : Type, ∃ T : Triangulation M κ, Finite T.Vertex ∧ Finite T.complex.faces ∧
      ∀ i, OnFaces T (A i) := by
  let _ := isCompact_iff_compactSpace.mp hm
  let R (i : I) (y z : X) := ∀ u v : M, u.val = y → v.val = z → (u ∈ A i ↔ v ∈ A i)
  have h (x) (hx : x ∈ M) : ChartRule C x (fun y z => ∀ i, R i y z) :=
    Rule.all (P := fun i y z => R i ((C x).e.symm y) ((C x).e.symm z))
      (fun i => ht i x hx)
  obtain ⟨κ,T,he⟩ := compact_chart_rules ha hm hs h
  exact ⟨κ,T,T.finite_vertices,T.finite_faces,fun i =>
    ⟨hc i,fun {x y} e => (he e i x y rfl rfl).mp⟩⟩

theorem compact_common_faces [Finite J] (ha : RealAtlas C n) (hm : IsCompact M)
    (hs : Semianalytic C M) (hk : ∀ j, IsCompact (K j))
    (V : ∀ j, Triangulation (K j) (ι j))
    (h : ∀ j s, s ∈ (V j).complex.faces → TraceRule C M (Trace M _ (V j) s)) :
    ∃ κ : Type, ∃ W : Triangulation M κ, Finite W.Vertex ∧ Finite W.complex.faces ∧
      ∀ j s, s ∈ (V j).complex.faces → OnFaces W (Trace M _ (V j) s) := by
  let _ : ∀ j, CompactSpace ↥(K j) := fun j => isCompact_iff_compactSpace.mp (hk j)
  let _ : ∀ j, Finite (V j).complex.faces := fun j => (V j).finite_faces
  let A := fun p : (Σ j, (V j).complex.faces) => Trace M _ (V p.1) p.2.val
  have hc (p) : IsClosed (A p) :=
    (((patch_mark (V p.1) p.2.val).closed.isCompact.image continuous_subtypeVal).isClosed).preimage continuous_subtypeVal
  obtain ⟨κ,W,hv,hf,he⟩ := common_compact_cells ha hm hs hc
    (fun p => h _ _ p.2.property)
  exact ⟨κ,W,hv,hf,fun j s h' => he ⟨j,⟨s,h'⟩⟩⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
