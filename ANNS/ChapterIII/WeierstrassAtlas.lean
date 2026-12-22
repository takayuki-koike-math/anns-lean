module

public import ANNS.ChapterIII.WeierstrassInduction
public import ANNS.ChapterIII.RealZeroFiniteMaps

/-! # The local ambient conclusion of III.2.55 in every dimension

The coordinates are those of a RealAtlas. No complex analyticity of the
transition functions, or global embedding of the ambient space, is used.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

open scoped Classical

open Set Filter Topology ANNS.SimplicialStars
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open Triangulations Underlying CWBridge ComplexTangent WeierstrassLift

variable {X I : Type} [TopologicalSpace X] {C : X → Chart X} {S : I → Set X}

/-- Every prescribed neighborhood contains an ambient triangulated neighborhood
simultaneously respecting the given locally real analytic zero sets. -/
theorem real_zero_local_cells [Finite I] {n : ℕ} (ha : RealAtlas C n) (hs : ∀ i, RealZero C (S i))
    (x : X) {O : Set X} (ho : O ∈ 𝓝 x) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ O ∧
      ∃ κ : Type, ∃ T : Triangulation V κ, ∀ i, OnFaces T (Subtype.val ⁻¹' S i) := by
  let e := (C x).e
  have hx : x ∈ e.source := ha.2.1 x
  let c := Homeomorph.addRight (e x)
  have hc : c 0 = e x := zero_add _
  have hc' : AnalyticAt ℝ c 0 := analyticAt_id.add analyticAt_const
  choose F hF hE using fun i => hs i x
  let g i := F i ∘ c
  have hg (i : I) : AnalyticAt ℝ (g i) 0 := (hF i).comp_of_eq hc' hc
  have hv : Tendsto (e.symm ∘ c) (𝓝 0) (𝓝 x) := by
    have hh : Tendsto c (𝓝 0) (𝓝 (e x)) := hc ▸ c.continuous.tendsto 0
    have ht : Tendsto e.symm (𝓝 (e x)) (𝓝 x) :=
      by simpa only [e.left_inv hx] using (e.symm.continuousAt (e.map_source hx)).tendsto
    exact ht.comp hh
  have ht : c ⁻¹' e.target ∈ 𝓝 0 :=
    (e.open_target.preimage c.continuous).mem_nhds (show c 0 ∈ e.target by rw [hc]; exact e.map_source hx)
  obtain ⟨D,hD,hz,hu,κ,T,hT⟩ := WeierstrassLift.finite_dimensional (H (C x).dim) I g hg _
    (inter_mem ht (hv (inter_mem ho (eventually_all.mpr hE))))
  let j (y : D) := e.symm (c y.val)
  have hsub : c '' D ⊆ e.target := by
    rintro _ ⟨y,hy,rfl⟩
    exact (hu hy).1
  have hj : IsEmbedding j := by
    let k : D → e.target := fun y => ⟨c y.val,(hu y.property).1⟩
    have hk : IsEmbedding k := IsEmbedding.of_comp
      ((c.continuous.comp continuous_subtypeVal).subtype_mk _)
      continuous_subtypeVal (c.isEmbedding.comp IsEmbedding.subtypeVal)
    exact e.symm.isOpenEmbedding_restrict.isEmbedding.comp hk
  have hr : range j = e.symm '' (c '' D) := by
    ext y
    constructor
    · rintro ⟨u,rfl⟩
      exact ⟨_,⟨_,u.property,rfl⟩,rfl⟩
    rintro ⟨_,⟨u,hu',rfl⟩,rfl⟩
    exact ⟨⟨u,hu'⟩,rfl⟩
  let d := hj.toHomeomorph.symm
  have hopen : IsOpen (range j) := by
    rw [hr]
    exact e.symm.isOpen_image_of_subset_source (c.isOpenMap _ hD) hsub
  refine ⟨range j,hopen,⟨⟨0,hz⟩,?_⟩,?_,κ,along d T,fun i => ?_⟩
  · change e.symm (c 0) = x
    rw [hc,e.left_inv hx]
  · rintro _ ⟨u,rfl⟩
    exact (hu u.property).2.1
  have eq : (Subtype.val : range j → X) ⁻¹' S i = d ⁻¹' {u | g i u.val = 0} := by
    ext v
    have ev : j (d v) = v.val := congrArg Subtype.val (hj.toHomeomorph.apply_symm_apply v)
    change v.val ∈ S i ↔ F i (c (d v).val) = 0
    have hh : j (d v) ∈ S i ↔ F i (e (j (d v))) = 0 := (hu (d v).property).2.2 i
    have hback : e (j (d v)) = c (d v).val := e.right_inv (hu (d v).property).1
    rwa [hback,ev] at hh
  rw [eq]
  exact ⟨(hT i).closed.preimage d.continuous,fun {u v} he =>
    (hT i).shared (x := d u) (y := d v) he⟩

/-- The open-cell formulation in the public external input, on a neighborhood. -/
theorem real_zero_local [Finite I] {n : ℕ} (ha : RealAtlas C n) (hs : ∀ i, RealZero C (S i))
    (x : X) {O : Set X} (ho : O ∈ 𝓝 x) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ O ∧
      ∃ c : Topology.CWComplex (univ : Set V), letI := c
        Nonempty (Cells.Structure V) ∧ ∀ i, Adapted ((Subtype.val : V → X) ⁻¹' S i) := by
  obtain ⟨V,hv,hx,hO,_,T,hT⟩ := real_zero_local_cells ha hs x ho
  exact ⟨V,hv,hx,hO,complex T,⟨structureOf T⟩,fun i => (hT i).adapted⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
