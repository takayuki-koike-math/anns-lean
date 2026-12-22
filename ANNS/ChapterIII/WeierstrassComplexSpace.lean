module

public import ANNS.ChapterIII.WeierstrassAtlas
public import ANNS.ChapterIII.EmbeddedArrangements
public import ANNS.ChapterIII.QuotientPatch
public import ANNS.ChapterIII.ClosedAnalyticImage

/-! # Local compatible triangulations of complex spaces

In a quotient chart we add the support of the defining ideal to the finite
family of analytic images in the ambient domain. Restricting the resulting
triangulation to that support works also at singular points.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open Set Filter Topology ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open ANNS.ChapterII.Ringed Triangulations

/- Transfer the ambient conclusion through the two embeddings of a chart.
The prescribed neighborhood in the original space need not be open. -/
private theorem local_cells_via_chart {X Y Z I : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [T2Space Z]
    {e : X → Y} {j : X → Z} {S : I → Set Y}
    (he : IsOpenEmbedding e) (hj : IsEmbedding j) (c : X) {y : Y} (hc : e c = y)
    {O : Set Y} (ho : O ∈ 𝓝 y)
    (ambient : ∀ N ∈ 𝓝 (j c), ∃ D : Set Z, IsOpen D ∧ j c ∈ D ∧ D ⊆ N ∧
      ∃ κ : Type, ∃ T : Triangulation D κ, OnFaces T (Subtype.val ⁻¹' range j) ∧
        ∀ i, OnFaces T (Subtype.val ⁻¹' (j '' (e ⁻¹' S i)))) :
    ∃ V : Set Y, IsOpen V ∧ y ∈ V ∧ V ⊆ O ∧
      ∃ κ : Type, ∃ U : Triangulation V κ, ∀ i, OnFaces U (Subtype.val ⁻¹' S i) := by
  subst y
  have hn : e ⁻¹' O ∈ 𝓝 c := he.continuous.continuousAt ho
  rw [hj.isInducing.nhds_eq_comap] at hn
  obtain ⟨N,hN,hsub⟩ := mem_comap.mp hn
  obtain ⟨D,hD,hd,hDN,κ,T,hr,hT⟩ := ambient N hN
  let A := j ⁻¹' D
  let q : A → Y := fun z => e z.val
  have hq : IsOpenEmbedding q := he.comp (hD.preimage hj.continuous).isOpenEmbedding_subtypeVal
  let d := hq.isEmbedding.toHomeomorph.symm
  let k : A → D := fun z => ⟨j z.val,z.property⟩
  have hk : IsEmbedding k := IsEmbedding.of_comp
    ((hj.continuous.comp continuous_subtypeVal).subtype_mk _)
    continuous_subtypeVal (hj.comp IsEmbedding.subtypeVal)
  let u := k ∘ d
  have hu : IsEmbedding u := hk.comp d.isEmbedding
  have heq : range u = (Subtype.val : D → Z) ⁻¹' range j := by
    ext z
    constructor
    · rintro ⟨v,rfl⟩
      exact ⟨(d v).val,rfl⟩
    rintro ⟨b,hb⟩
    have hb' : b ∈ A := by
      change j b ∈ D
      rw [hb]
      exact z.property
    obtain ⟨v,hv⟩ := d.surjective ⟨b,hb'⟩
    refine ⟨v,Subtype.ext ?_⟩
    change j (d v).val = z.val
    rw [hv]
    exact hb
  rw [← heq] at hr
  obtain ⟨U,hU⟩ := hr.embedded_cells hu
  refine ⟨range q,hq.isOpen_range,⟨⟨c,hd⟩,rfl⟩,?_,κ,U,fun i => ?_⟩
  · rintro _ ⟨v,rfl⟩
    exact hsub (hDN v.property)
  have htrace : (Subtype.val : range q → Y) ⁻¹' S i =
      u ⁻¹' ((Subtype.val : D → Z) ⁻¹' (j '' (e ⁻¹' S i))) := by
    ext v
    have hv : e (d v).val = v.val :=
      congrArg Subtype.val (hq.isEmbedding.toHomeomorph.apply_symm_apply v)
    change v.val ∈ S i ↔ j (d v).val ∈ j '' (e ⁻¹' S i)
    constructor
    · intro h
      exact ⟨(d v).val,show e (d v).val ∈ S i from hv.symm ▸ h,rfl⟩
    rintro ⟨b,hb,he'⟩
    have hb' : e b = v.val := (congrArg e (hj.injective he')).trans hv
    exact hb' ▸ (show e b ∈ S i from hb)
  rw [htrace]
  exact ⟨(hT i).closed.preimage hu.continuous,fun {v w} h => (hT i).shared (hU h)⟩

variable {R : LocRingSpC} {I : Type} [Finite I] {S : I → Set R.space}

/-- Every neighborhood of a point of a complex space contains an open
neighborhood with one triangulation adapted to all the given analytic subsets.
Neither reducedness nor a pure dimension hypothesis is required. -/
theorem complex_local_cells (h : IsComplexSpace R) (hs : ∀ i, AnalyticSubset R (S i))
    (x : R.space) {O : Set R.space} (ho : O ∈ 𝓝 x) :
    ∃ V : Set R.space, IsOpen V ∧ x ∈ V ∧ V ⊆ O ∧
      ∃ κ : Type, ∃ T : Triangulation V κ, ∀ i, OnFaces T (Subtype.val ⁻¹' S i) := by
  let P := h.patch x
  let J := P.ideal
  let e : J.base → R.space := P.i.val.base
  let j : J.base → (model P.domain).space := J.j
  let : T2Space (model P.domain).space := (example_2_3_domain P.domain).hausdorff
  have he : IsOpenEmbedding e := P.immersion.base_open
  have hj : IsEmbedding j := J.inclusion_closed.isEmbedding
  refine local_cells_via_chart (S := S) he hj P.center P.atCenter ho ?_
  intro N hN
  let F : Option I → Set (model P.domain).space
    | none => range j
    | some i => j '' (e ⁻¹' S i)
  have hF : ∀ i, AnalyticSubset (model P.domain) (F i) := by
    intro i
    cases i with
    | none =>
      change AnalyticSubset (model P.domain) (range J.inclusionMap.val.base)
      rw [J.inclusion_range]
      exact analytic_support J P.coherent.1
    | some i =>
      exact IdealComparison.image_analytic J (e ⁻¹' S i) P.coherent.1
        (analytic_preimage (hs i) P.i)
  choose a ha using fun y => (model_pure P.domain y).patch
  obtain ⟨D,hD,hd,hDN,κ,T,hT⟩ := real_zero_local_cells (S := F)
    (Underlying.forget (ComplexGeometry.induced a) ha)
    (fun i => Underlying.real_zero a (hF i)) (j P.center) hN
  exact ⟨D,hD,hd,hDN,κ,T,hT none,fun i => hT (some i)⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
