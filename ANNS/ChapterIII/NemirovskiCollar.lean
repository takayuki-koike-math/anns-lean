module

public import ANNS.ChapterIII.NemirovskiContact

/-! # ANNS III.2.191. Shrink the ambient open set once, retaining a compact collar of a compact regular zero level. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1730000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Nemirovski

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open Set Filter Function
open scoped ContDiff Topology
variable {X : Type} [TopologicalSpace X] {ψ g : X → ℝ} {x y : X} {a b t : ℝ}
variable {V W U K M : Set X}

theorem compact_band (k : IsCompact (closure W)) (o : IsOpen W)
    (c : ContinuousOn ψ (closure W)) (e : ∀ z ∈ closure W, ψ z = 0 → z ∈ W) :
    ∃ a : ℝ, 0 < a ∧ IsCompact (slab (W.domRestrict ψ) a) := by
  have h : IsCompact (ψ '' (closure W \ W)) :=
    (k.diff o).image_of_continuousOn (c.mono sdiff_subset)
  have hz : (0 : ℝ) ∈ (ψ '' (closure W \ W))ᶜ := by
    rintro ⟨z,⟨hz,hn⟩,v⟩
    exact hn (e z hz v)
  obtain ⟨a,ha,b⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (h.isClosed.isOpen_compl.mem_nhds hz)
  let L := closure W
  let _ : CompactSpace L := isCompact_iff_compactSpace.mp k
  have hl : IsCompact (slab (L.domRestrict ψ) a) :=
    (isClosed_Icc.preimage (continuousOn_iff_continuous_domRestrict.mp c)).isCompact
  have T : Topology.IsInducing (Subtype.val : W → X) := ⟨rfl⟩
  refine ⟨a,ha,T.isCompact_iff.mpr ?_⟩
  have E : Subtype.val '' slab (W.domRestrict ψ) a = Subtype.val '' slab (L.domRestrict ψ) a := by
    ext z
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨⟨z.val,subset_closure z.property⟩,hz,rfl⟩
    rintro ⟨z,hz,rfl⟩
    have s : z.val ∈ W := by
      by_contra n
      have v : ψ z.val ∈ Icc (-a) 0 := hz
      have m : ψ z.val ∈ Metric.closedBall (0:ℝ) a := by
        rw [Metric.mem_closedBall,Real.dist_eq,sub_zero,abs_le]
        exact ⟨v.1,v.2.trans ha.le⟩
      exact b m ⟨z.val,⟨z.property,n⟩,rfl⟩
    exact ⟨⟨z.val,s⟩,hz,rfl⟩
  rw [E]
  exact hl.image continuous_subtypeVal

theorem collar [LocallyCompactSpace X] [T2Space X] (h : IsCompact M)
    (o : IsOpen V) (i : M ⊆ V) (c : ContinuousOn ψ V)
    (d : ∀ z ∈ V, ψ z = 0 → z ∈ M) :
    ∃ W : Opens X, M ⊆ W ∧ (W : Set X) ⊆ V ∧
      ∃ a : ℝ, 0 < a ∧ IsCompact (slab ((W : Set X).domRestrict ψ) a) := by
  obtain ⟨W,hW,f,j,k⟩ := exists_open_between_and_isCompact_closure h o i
  exact ⟨⟨W,hW⟩,f,subset_closure.trans j,compact_band k hW (c.mono j)
    (fun z hz v => f (d z (j hz) v))⟩

theorem strip_nonempty (o : IsOpen W) (c : ContinuousOn ψ W)
    (p : x ∈ frontier U) (hx : x ∈ W) (d : ψ x = 0)
    (e : ∀ y ∈ W, y ∈ U → ψ y < 0) (ha : 0 < a) :
    (strip (W.domRestrict ψ) a).Nonempty := by
  have l : ∀ᶠ y in 𝓝 x, -a < ψ y :=
    (c.continuousAt (o.mem_nhds hx)).eventually (lt_mem_nhds (by rwa [d,neg_lt_zero]))
  obtain ⟨y,⟨hy,k⟩,s⟩ := (mem_closure_iff_nhds.mp p.1) _
    (inter_mem (o.mem_nhds hx) l)
  exact ⟨⟨y,hy⟩,k,e y hy s⟩

end ANNS.ChapterIII.Nemirovski
