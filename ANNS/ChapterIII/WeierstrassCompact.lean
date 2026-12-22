module

public import ANNS.ChapterIII.WeierstrassCover
public import ANNS.ChapterIII.FaceNeighborhoodBasis
public import ANNS.ChapterIII.EmbeddedArrangements
public import ANNS.ChapterII.FaceNeighborhoodCompact

/-! # Compact triangulated patches for locally finite families of real zero sets

The closure of an open vertex star is compact and is the closure of
its interior. Its ambient frontier and all the given tests restrict to
subcomplexes of the same finite triangulation. Such patches have a
countable locally finite subfamily whose interiors cover the space.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

open Set Filter Topology TopologicalSpace ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open Triangulations Underlying CWBridge ChapterII.FaceNeighborhood

variable {X I ι : Type} [TopologicalSpace X] {C : X → Chart X} {S : I → Set X}
    {T : Triangulation X ι} {A : Set X}

/-- Finiteness refers to the actual vertices and faces. The frontier is
taken in the original space before restriction to the compact patch. -/
def FinitePatch (S : I → Set X) (K : Set X) : Prop :=
  ∃ κ : Type, ∃ U : Triangulation K κ, Finite U.Vertex ∧ Finite U.complex.faces ∧
    IsSubcomplex U (Subtype.val ⁻¹' frontier K) ∧ ∀ i, IsSubcomplex U (Subtype.val ⁻¹' S i)

variable [T2Space X]

/-- Closure preserves unions of open simplices. The star of the carrier
of a point in the closure meets the original set in a coface. -/
theorem closure_on_faces (h : ∀ {x y}, Shared T x y → x ∈ A → y ∈ A) :
    OnFaces T (closure A) := by
  refine ⟨isClosed_closure,?_⟩
  rintro x y ⟨s,hx,hy⟩ hxA
  obtain ⟨z,hz,hzA⟩ := mem_closure_iff.mp hxA _
    ((isOpen_star T.complex s).preimage T.homeomorph.continuous) hx.2
  obtain ⟨t,ht,htz⟩ := exists_face (T.homeomorph z).property
  have hs : s ⊆ t := by
    intro i hi
    exact by_contra fun hn => (hz i hi).ne' (htz.1.2.1 i hn)
  have he : stratum T t ⊆ A := fun _ hw => h ⟨t,htz,hw⟩ hzA
  apply closure_mono he
  rw [FiniteLift.stratum_closure ht]
  exact closedFace_mono hs hy.1

theorem frontier_on_faces (h : OnFaces T A) : OnFaces T (frontier A) := by
  have hc : OnFaces T (closure Aᶜ) :=
    closure_on_faces fun e hx hy => hx (h.shared e.symm hy)
  rw [closure_compl] at hc
  rw [frontier,h.closed.closure_eq]
  exact h.inter hc

theorem closed_star_on_faces (T : Triangulation X ι) (v : T.Vertex) :
    OnFaces T (closure (T.openStar v)) := by
  apply closure_on_faces
  rintro x y ⟨s,hx,hy⟩ hm i hi
  apply hy.2
  exact by_contra fun hn => (hm i hi).ne' (hx.1.2.1 i hn)

/-- Restrict a triangulation on an open set to a compact union of its faces. -/
theorem finite_patch_of_faces {V K : Set X} (hv : IsOpen V) (hk : IsCompact K)
    (hkv : K ⊆ V) {R : Triangulation V ι} (hr : OnFaces R (Subtype.val ⁻¹' K))
    (hs : ∀ i, OnFaces R (Subtype.val ⁻¹' S i)) : FinitePatch S K := by
  let f : K → V := Set.inclusion hkv
  have he : range f = (Subtype.val : V → X) ⁻¹' K := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact x.property
    intro hy
    exact ⟨⟨y.val,hy⟩,Subtype.ext rfl⟩
  have ham : OnFaces R (range f) := he.symm ▸ hr
  obtain ⟨U,hu⟩ := ham.embedded_cells (IsEmbedding.inclusion hkv)
  have hb : OnFaces R (Subtype.val ⁻¹' frontier K) := by
    rw [hv.isOpenMap_subtypeVal.preimage_frontier_eq_frontier_preimage continuous_subtypeVal]
    exact frontier_on_faces hr
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hk
  let _ := complex U
  let P := structureOf U
  have sub (B : Set X) (hB : OnFaces R (Subtype.val ⁻¹' B)) :
      IsSubcomplex P.triangulation (Subtype.val ⁻¹' B) := by
    have huB : OnFaces U (Subtype.val ⁻¹' B) :=
      ⟨hB.closed.preimage (IsEmbedding.inclusion hkv).continuous,fun h => hB.shared (hu h)⟩
    exact as_faces P huB.closed huB.adapted
  exact ⟨_,P.triangulation,P.triangulation.finite_vertices,P.triangulation.finite_faces,
    sub _ hb,fun i => sub _ (hs i)⟩

variable {n : ℕ}

theorem real_zero_compact_cells (ha : RealAtlas C n) (hs : ∀ i, RealZero C (S i))
    (hl : LocallyFinite S) (x : X) {D : Set X} (hd : D ∈ 𝓝 x) :
    ∃ K : Set X, IsCompact K ∧ K ∈ 𝓝 x ∧ K ⊆ D ∧ closure (interior K) = K ∧
      FinitePatch S K := by
  obtain ⟨V,hv,hx,hvD,ι,R,hr⟩ := real_zero_local_finite_cells ha hs hl x hd
  let p : V := ⟨x,hx⟩
  obtain ⟨v,hp⟩ := mem_iUnion.mp (show p ∈ ⋃ v, R.openStar v by rw [R.iUnion_openStar]; trivial)
  let B : Set X := Subtype.val '' R.openStar v
  let K : Set X := Subtype.val '' closure (R.openStar v)
  have hk : IsCompact K := (compact_star R v).image continuous_subtypeVal
  have hkV : K ⊆ V := by
    rintro _ ⟨y,_,rfl⟩
    exact y.property
  have ho : IsOpen B := hv.isOpenMap_subtypeVal _ (R.isOpen_openStar v)
  have hi : B ⊆ K := image_mono subset_closure
  have he : K ⊆ closure B := image_closure_subset_closure_image continuous_subtypeVal
  refine ⟨K,hk,mem_of_superset (ho.mem_nhds ⟨p,hp,rfl⟩) hi,hkV.trans hvD,
    Subset.antisymm (closure_minimal interior_subset hk.isClosed)
      (he.trans (closure_mono (interior_maximal hi ho))),finite_patch_of_faces hv hk hkV ?_ hr⟩
  unfold K
  rw [Subtype.val_injective.preimage_image]
  exact closed_star_on_faces R v

/-- The closed patches themselves are locally finite and their interiors cover.
No common subdivision of different patches is required here. -/
theorem real_zero_compact_cover [SecondCountableTopology X] (ha : RealAtlas C n)
    (hs : ∀ i, RealZero C (S i)) (hl : LocallyFinite S)
    {O : X → Set X} (ho : ∀ x, O x ∈ 𝓝 x) :
    ∃ (J : Type) (_ : Countable J) (K : J → Set X), (⋃ j, interior (K j)) = univ ∧
      LocallyFinite K ∧ (∀ j, IsCompact (K j)) ∧ (∀ j, closure (interior (K j)) = K j) ∧
      (∀ j, ∃ x ∈ interior (K j), K j ⊆ O x) ∧ ∀ j, FinitePatch S (K j) := by
  let _ := real_atlas_locally_compact ha
  let L := {K : Set X // IsCompact K ∧ closure (interior K) = K ∧
    (∃ x ∈ interior K, K ⊆ O x) ∧ FinitePatch S K}
  let U : L → Opens X := fun K => ⟨interior K.val,isOpen_interior⟩
  have basis (x : X) (D : Set X) (hd : D ∈ 𝓝 x) :
      ∃ i : L, x ∈ U i ∧ (U i : Set X) ⊆ D := by
    obtain ⟨K,hk,hx,hD,he,ht⟩ := real_zero_compact_cells ha hs hl x (inter_mem hd (ho x))
    have hi := mem_interior_iff_mem_nhds.mpr hx
    exact ⟨⟨K,hk,he,⟨x,hi,fun _ hz => (hD hz).2⟩,ht⟩,hi,fun _ hz => (hD (interior_subset hz)).1⟩
  obtain ⟨J,c,u,he,hf⟩ := Bumping.Support.basis_cover (CompactExhaustion.choice X) U basis
  refine ⟨J,c,fun j => (u j).val,?_,?_,fun j => (u j).property.1,
    fun j => (u j).property.2.1,fun j => (u j).property.2.2.1,fun j => (u j).property.2.2.2⟩
  · apply eq_univ_of_forall
    intro x
    obtain ⟨j,hj⟩ := Opens.mem_iSup.mp (show x ∈ iSup (U ∘ u) by rw [he]; trivial)
    exact mem_iUnion.mpr ⟨j,hj⟩
  exact hf.closure.subset fun j => (u j).property.2.1.ge

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
