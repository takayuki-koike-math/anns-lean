module

public import ANNS.ChapterIII.WeierstrassAtlas
public import ANNS.ChapterIII.GrauertBallBasis

/-! # A countable locally finite cover by triangulated neighborhoods

The cover is chosen from the basis of simultaneously triangulated open
sets. Each closure is compact and lies in a prescribed neighborhood.
The triangulations are local and no agreement on overlaps is asserted.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

open Set Filter Topology TopologicalSpace ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open Triangulations Underlying CWBridge

variable {X I : Type} [TopologicalSpace X] {C : X → Chart X} {S : I → Set X}
    {O : X → Set X}

theorem real_atlas_locally_compact {n : ℕ} (ha : RealAtlas C n) : LocallyCompactSpace X := by
  constructor
  intro x D hD
  let e := (C x).e
  have hx : x ∈ e.source := ha.2.1 x
  have h : e.target ∩ e.symm ⁻¹' D ∈ 𝓝 (e x) :=
    inter_mem (e.open_target.mem_nhds (e.map_source hx)) (e.tendsto_symm hx hD)
  obtain ⟨K,⟨hk,hc⟩,hK⟩ := (compact_basis_nhds (e x)).mem_iff.mp h
  have hm := e.symm.image_mem_nhds (e.map_source hx) hk
  rw [e.left_inv hx] at hm
  exact ⟨_,hm,image_subset_iff.mpr (fun _ hy => (hK hy).2),
    hc.image_of_continuousOn (e.continuousOn_symm.mono (fun _ hy => (hK hy).1))⟩

/-- At a point only the finitely many tests meeting a neighborhood are needed. -/
theorem real_zero_local_finite_cells {n : ℕ} (ha : RealAtlas C n) (hs : ∀ i, RealZero C (S i))
    (hl : LocallyFinite S) (x : X) {D : Set X} (hd : D ∈ 𝓝 x) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ D ∧
      ∃ κ : Type, ∃ T : Triangulation V κ, ∀ i, OnFaces T (Subtype.val ⁻¹' S i) := by
  obtain ⟨N,hN,hf⟩ := hl x
  let J := {i | (S i ∩ N).Nonempty}
  let _ : Finite J := hf.to_subtype
  obtain ⟨V,hv,hx,hd',κ,T,ht⟩ := real_zero_local_cells ha
    (S := fun i : J => S i.val) (fun i => hs i.val) x (inter_mem hd hN)
  refine ⟨V,hv,hx,fun _ hy => (hd' hy).1,κ,T,?_⟩
  intro i
  by_cases hi : i ∈ J
  · exact ht ⟨i,hi⟩
  have he : (Subtype.val : V → X) ⁻¹' S i = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun y hy => hi ⟨y.val,hy,(hd' y.property).2⟩
  rw [he]
  exact OnFaces.empty

variable [T2Space X] [SecondCountableTopology X]

/-- The locally finite version permits infinitely many locally analytic zero sets. -/
theorem real_zero_cover_locally_finite {n : ℕ} (ha : RealAtlas C n) (hs : ∀ i, RealZero C (S i))
    (hl : LocallyFinite S) (ho : ∀ x, O x ∈ 𝓝 x) :
    ∃ (J : Type) (_ : Countable J) (U : J → Opens X),
      iSup U = ⊤ ∧ LocallyFinite (fun j => (U j : Set X)) ∧
      (∀ j, IsCompact (closure (U j : Set X))) ∧
      (∀ j, ∃ x ∈ U j, closure (U j : Set X) ⊆ O x) ∧
      ∀ j, ∃ κ : Type, ∃ T : Triangulation (U j) κ, ∀ i, OnFaces T (Subtype.val ⁻¹' S i) := by
  let _ := real_atlas_locally_compact ha
  let L := {V : Opens X // IsCompact (closure (V : Set X)) ∧
    (∃ x ∈ V, closure (V : Set X) ⊆ O x) ∧
    ∃ κ : Type, ∃ T : Triangulation V κ, ∀ i, OnFaces T (Subtype.val ⁻¹' S i)}
  have basis (x : X) (D : Set X) (hd : D ∈ 𝓝 x) :
      ∃ i : L, x ∈ i.val ∧ (i.val : Set X) ⊆ D := by
    obtain ⟨K,⟨hk,hc⟩,hK⟩ := (compact_basis_nhds x).mem_iff.mp (inter_mem hd (ho x))
    obtain ⟨V,hv,hx,hvK,ht⟩ := real_zero_local_finite_cells ha hs hl x hk
    have hcl := closure_minimal hvK hc.isClosed
    exact ⟨⟨⟨V,hv⟩,hc.of_isClosed_subset isClosed_closure hcl,
      ⟨x,hx,fun _ hy => (hK (hcl hy)).2⟩,ht⟩,hx,fun _ hy => (hK (hvK hy)).1⟩
  obtain ⟨J,c,u,he,hf⟩ := Bumping.Support.basis_cover (CompactExhaustion.choice X)
    (fun i : L => i.val) basis
  exact ⟨J,c,fun j => (u j).val,he,hf,fun j => (u j).property.1,
    fun j => (u j).property.2.1,fun j => (u j).property.2.2⟩

variable [Finite I]

theorem real_zero_cover_cells {n : ℕ} (ha : RealAtlas C n) (hs : ∀ i, RealZero C (S i))
    (ho : ∀ x, O x ∈ 𝓝 x) :
    ∃ (J : Type) (_ : Countable J) (U : J → Opens X),
      iSup U = ⊤ ∧ LocallyFinite (fun j => (U j : Set X)) ∧
      (∀ j, IsCompact (closure (U j : Set X))) ∧
      (∀ j, ∃ x ∈ U j, closure (U j : Set X) ⊆ O x) ∧
      ∀ j, ∃ κ : Type, ∃ T : Triangulation (U j) κ, ∀ i, OnFaces T (Subtype.val ⁻¹' S i) :=
  real_zero_cover_locally_finite ha hs (locallyFinite_of_finite S) ho

/-- The finite-family conclusion in the CW language of RealTriangulation on each member. -/
theorem real_zero_cover {n : ℕ} (ha : RealAtlas C n) (hs : ∀ i, RealZero C (S i))
    (ho : ∀ x, O x ∈ 𝓝 x) :
    ∃ (J : Type) (_ : Countable J) (U : J → Opens X),
      iSup U = ⊤ ∧ LocallyFinite (fun j => (U j : Set X)) ∧
      (∀ j, IsCompact (closure (U j : Set X))) ∧
      (∀ j, ∃ x ∈ U j, closure (U j : Set X) ⊆ O x) ∧
      ∀ j, ∃ c : Topology.CWComplex (univ : Set (U j)), letI := c
        Nonempty (Cells.Structure (U j)) ∧ ∀ i, Adapted ((Subtype.val : U j → X) ⁻¹' S i) := by
  obtain ⟨J,hJ,U,he,hf,hc,hsub,ht⟩ := real_zero_cover_cells ha hs ho
  refine ⟨J,hJ,U,he,hf,hc,hsub,?_⟩
  intro j
  obtain ⟨_,T,hT⟩ := ht j
  exact ⟨complex T,⟨structureOf T⟩,fun i => (hT i).adapted⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
