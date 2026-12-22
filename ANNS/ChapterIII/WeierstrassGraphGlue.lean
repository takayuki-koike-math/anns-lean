module

public import ANNS.ChapterIII.WeierstrassJunction

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

open Set Function Topology ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.Triangulations.WeierstrassLift.Relative

variable {X Y ι κ : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {T : Triangulation X ι} {U : Triangulation Y κ} {f : Y → X} {B : Set ι}

open CWBridge
variable {M D : Set X}

/-- The old open simplices which meet the common part have dimension at most one. -/
def GraphOn (T : Triangulation X ι) (A : Set X) : Prop :=
  ∀ x ∈ A, ∀ s, Carried (T.homeomorph x).val s → s.card ≤ 2

theorem graph_subdivision {A : Set X} (hg : GraphOn T A)
    {V : Triangulation X (Finset ι)} (hv : Nested.Subdivides T V) : GraphOn V A := by
  intro x hx σ hσ
  have hc := (hv x σ hσ).1
  obtain ⟨s,hs,hl⟩ := hc.top hσ.nonempty
  have h2 := hg x hx s (Motion.top_face hv hσ hs hl)
  have hle : σ.card ≤ (Finset.Icc 1 2).card := by
    refine Finset.card_le_card_of_injOn Finset.card ?_ ?_
    · intro t ht
      exact Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr (hc.ne _ ht),
        (Finset.card_le_card (hl t ht)).trans h2⟩
    intro t ht u hu e
    exact Finset.eq_of_subset_of_card_le (hc.sub ht hu e.le) e.ge
  exact hle.trans (by decide)

theorem trace_eq (h : M ⊆ D) (T : Triangulation D ι) (s : Finset ι) :
    Trace M D T s = (Set.inclusion h) ⁻¹' patch T s := by
  ext x
  constructor
  · rintro ⟨a,ha,he⟩
    have e : a = Set.inclusion h x := Subtype.ext he
    exact (show Set.inclusion h x ∈ patch T s from e ▸ ha)
  exact fun hx => ⟨_,hx,rfl⟩

theorem graph_frontier (h : M ⊆ D) (V : Triangulation D ι)
    (hg : GraphOn V (Subtype.val ⁻¹' M)) (s : Finset ι) :
    (frontier (Trace M D V s)).Finite := by
  rw [trace_eq h]
  let e := Set.inclusion h
  let c : M → realization V.complex := V.homeomorph ∘ e
  have cc : Continuous c := V.homeomorph.continuous.comp (IsEmbedding.inclusion h).continuous
  have ci : Injective c := V.homeomorph.injective.comp (IsEmbedding.inclusion h).injective
  let Z := fun i : ι => {x : M | (c x).val ∈ closedFace {i}}
  have hz (i : ι) : (Z i).Subsingleton :=
    fun _ hx _ hy => ci (Subtype.ext (single_unique hx hy))
  refine (s.finite_toSet.biUnion (t := Z) (fun i _ => (hz i).finite)).subset ?_
  intro x hx
  have hm : (c x).val ∈ closedFace s :=
    ((patch_mark V s).closed.preimage (IsEmbedding.inclusion h).continuous).frontier_subset hx
  obtain ⟨t,ht,hx'⟩ := carrier_exists hm
  have h2 := hg (e x) x.property t hx'
  by_cases ht1 : t.card = 1
  · obtain ⟨i,hi⟩ := Finset.card_eq_one.mp ht1
    subst t
    exact mem_iUnion₂.mpr ⟨i,ht (Finset.mem_singleton_self _),hx'.1⟩
  have ht2 : t.card = 2 := by
    have ht0 := Finset.card_pos.mpr hx'.nonempty
    omega
  have hs : c ⁻¹' star V.complex t ⊆ e ⁻¹' patch V s := by
    intro y hy
    obtain ⟨u,_,hu⟩ := exists_face (c y).property
    have htu : t ⊆ u := fun i hi =>
      by_contra fun hn => (hy i hi).ne' (hu.1.2.1 _ hn)
    have hu2 := hg (e y) y.property u hu
    have he := Finset.eq_of_subset_of_card_le htu (hu2.trans_eq ht2.symm)
    exact closedFace_mono (he ▸ ht : u ⊆ s) hu.1
  exact (hx.2 (interior_maximal hs ((isOpen_star V.complex t).preimage cc) hx'.2)).elim

/-- Glue a finite family along a common graph. Each piece has its own
triangulation. Only the incidence with the graph is prescribed, with no
compatibility of parametrizations or of the subdivisions of the graph. -/
theorem glue_graph [T2Space X] {J : Type} [Finite J] [Nonempty J] {I : J → Type} {K : J → Set X}
    (hc : ∀ x, ∃ j, x ∈ K j) (hk : ∀ j, IsCompact (K j)) (hM : IsClosed M)
    (hi : ∀ j k, j ≠ k → K j ∩ K k ⊆ M) (hs : ∀ j, M ⊆ K j)
    (T : ∀ j, Triangulation (K j) (I j))
    (ht : ∀ j, OnFaces (T j) (Subtype.val ⁻¹' M))
    (hg : ∀ j, GraphOn (T j) (Subtype.val ⁻¹' M)) :
    ∃ Λ : Type, ∃ U : Triangulation X Λ,
      ∀ S : Set X, (∀ j, OnFaces (T j) (Subtype.val ⁻¹' S)) → OnFaces U S := by
  have hl : LocallyFinite K := fun _ => ⟨univ,Filter.univ_mem,Set.toFinite _⟩
  choose V hv using fun j => Nested.subdivision (T j)
  let _ : ∀ j, CompactSpace ↥(K j) := fun j => isCompact_iff_compactSpace.mp (hk j)
  let _ : ∀ j, Finite (V j).complex.faces := fun j => (V j).finite_faces
  let j := Classical.arbitrary J
  have he : range (Set.inclusion (hs j)) = (Subtype.val : K j → X) ⁻¹' M := by
    ext x
    constructor
    · rintro ⟨a,rfl⟩
      exact a.property
    intro hx
    exact ⟨⟨x.val,hx⟩,Subtype.ext rfl⟩
  obtain ⟨A,_,_⟩ := (show OnFaces (T j) (range (Set.inclusion (hs j))) from
    he.symm ▸ ht j).induce_embedding (IsEmbedding.inclusion (hs j))
  let P := Σ k, (V k).complex.faces
  let L := fun p : P => Trace M _ (V p.1) p.2.val
  have hL (p : P) : IsClosed (L p) := by
    unfold L
    rw [trace_eq (hs p.1)]
    exact (patch_mark _ _).closed.preimage (IsEmbedding.inclusion _).continuous
  have hf (p : P) : (frontier (L p)).Finite :=
    graph_frontier (hs p.1) _ (graph_subdivision (hg p.1) (hv p.1)) _
  obtain ⟨κ,W,hw⟩ := mark_points (show Triangulable M from ⟨_,⟨A⟩⟩) (finite_iUnion hf)
  let := complex W
  let R := structureOf W
  have ha (p : P) : OnFaces R.triangulation (L p) :=
    OnFaces.of_subcomplex (as_faces R (hL p)
      (adapted_marked W (hL p) (fun x hx => hw x (mem_iUnion.mpr ⟨p,hx⟩))))
  obtain ⟨U,_,hu⟩ := glue_subdivision hl hc hk hM hi T ht V hv R.triangulation
    (fun k s h => ha ⟨k,⟨s,h⟩⟩)
  exact ⟨_,U,hu⟩

end ANNS.ChapterIII.Triangulations.WeierstrassLift.Relative
