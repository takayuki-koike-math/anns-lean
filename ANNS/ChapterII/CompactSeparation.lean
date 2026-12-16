module

public import ANNS.ChapterII.CompactTrace
public import ANNS.ChapterII.FiniteTupleShrinking

/-! # ANNS II.3.113. Separation only between points of the compact set (Stacks 09V3) -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.Comparison.Trace

universe u

variable {X : TopCat.{u}} {ι κ : Type u} {n : ℕ}

variable {Z : Set X}

open Set Topology

/-- Distinct points of Z have disjoint neighborhoods in the ambient space. -/
class PointSeparated {X : TopCat.{u}} (Z : Set X) : Prop where
  sep : ∀ x ∈ Z, ∀ y ∈ Z, x ≠ y → Disjoint (𝓝 x) (𝓝 y)

instance separated_of_T2 [T2Space X] (Z : Set X) : PointSeparated Z :=
  ⟨fun _ _ _ _ h ↦ disjoint_nhds_nhds.mpr h⟩

theorem space_T2 (Z : Set X) [PointSeparated Z] : T2Space (TopCat.of Z) := by
  constructor
  intro x y h
  have d := PointSeparated.sep x.val x.property y.val y.property (fun e ↦ h (Subtype.ext e))
  have sep : SeparatedNhds ({x.val} : Set X) {y.val} := by
    rwa [separatedNhds_iff_disjoint,nhdsSet_singleton,nhdsSet_singleton]
  obtain ⟨U,V,hu,hv,hx,hy,hdis⟩ := sep
  exact ⟨_,_,hu.preimage continuous_subtypeVal,hv.preimage continuous_subtypeVal,
    hx rfl,hy rfl,hdis.preimage Subtype.val⟩

theorem point_shrink [PointSeparated Z] (hZ : IsCompact Z) (W : Set X) (hw : IsOpen W)
    (x : Z) (hx : x.val ∈ W) :
    ∃ O : Set X, x.val ∈ O ∧ IsOpen O ∧ O ⊆ W ∧ closure O ⊆ Zᶜ ∪ W := by
  have hd : SeparatedNhds {x.val} (Z \ W) := by
    rw [separatedNhds_iff_disjoint,nhdsSet_singleton,(hZ.diff hw).disjoint_nhdsSet_right]
    intro y hy
    exact PointSeparated.sep _ x.property _ hy.1 (fun e ↦ hy.2 (e ▸ hx))
  obtain ⟨U,V,hu,hv,he,hv',d⟩ := hd
  refine ⟨U ∩ W,⟨he rfl,hx⟩,hu.inter hw,inter_subset_right,?_⟩
  intro y hy
  by_cases h : y ∈ Z
  · exact Or.inr (Classical.byContradiction fun e ↦ disjoint_left.mp (d.closure_left hv)
      (closure_mono inter_subset_left hy) (hv' ⟨h,e⟩))
  · exact Or.inl h

theorem trace_shrink [PointSeparated Z] (hZ : IsCompact Z)
    (W : ι → Set X) (hW : ∀ j, IsOpen (W j)) (hcover : Z ⊆ ⋃ j, W j) :
    ∃ V : ι → Set X, (∀ j, IsOpen (V j)) ∧ Z ⊆ ⋃ j, V j ∧
      (∀ j, V j ⊆ W j) ∧ ∀ j, closure (V j) ⊆ Zᶜ ∪ W j := by
  classical
  choose j hj using fun z : Z => mem_iUnion.mp (hcover z.property)
  choose O hzO hO hsO hclO using fun z : Z ↦ point_shrink hZ _ (hW (j z)) z (hj z)
  have hOcover : Z ⊆ ⋃ z : Z, O z := fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hzO ⟨x, hx⟩⟩
  obtain ⟨F, hF⟩ := hZ.elim_finite_subcover O hO hOcover
  let V : ι → Set X := fun k => ⋃ z ∈ F.filter (fun z => j z = k), O z
  refine ⟨V, ?_, ?_, ?_, ?_⟩
  · intro k
    exact isOpen_biUnion fun z _ => hO z
  · intro x hx
    obtain ⟨z, hzF, hxO⟩ := mem_iUnion₂.mp (hF hx)
    exact mem_iUnion.mpr ⟨j z, mem_iUnion₂.mpr ⟨z, Finset.mem_filter.mpr ⟨hzF, rfl⟩, hxO⟩⟩
  · intro k
    apply iUnion₂_subset
    intro z hz
    simpa only [(Finset.mem_filter.mp hz).2] using hsO z
  · intro k
    change closure (⋃ z ∈ F.filter (fun z => j z = k), O z) ⊆ Zᶜ ∪ W k
    rw [Finset.closure_biUnion]
    apply iUnion₂_subset
    intro z hz
    simpa only [(Finset.mem_filter.mp hz).2] using hclO z

theorem shrink_intersections [PointSeparated Z] [Finite ι] (hZ : IsCompact Z) (p : ℕ)
    (U : ι → Set X) (hU : ∀ j,IsOpen (U j)) (hcover : Z ⊆ ⋃ j,U j)
    (W : (Fin (p+1) → ι) → Set X) (hW : ∀ σ,IsOpen (W σ))
    (htrace : ∀ σ,W σ ∩ Z=(⋂ k,U (σ k)) ∩ Z) :
    ∃ V : ι → Set X,(∀ j,IsOpen (V j)) ∧ Z ⊆ ⋃ j,V j ∧
      (∀ j,V j ⊆ U j) ∧ ∀ σ : Fin (p+1) → ι,(⋂ k,V (σ k)) ⊆ W σ := by
  obtain ⟨P,hPo,hPc,hPs,hPU⟩ := trace_shrink hZ U hU hcover
  let bad : (Fin (p+1) → ι) → Set X := fun σ ↦ closure ((⋂ k,P (σ k)) \ W σ)
  have hbad (σ : Fin (p+1) → ι) : bad σ ∩ Z=∅ := by
    have hb : bad σ ⊆ (⋂ k,closure (P (σ k))) \ W σ :=
      closure_minimal
        (fun _ hx ↦ ⟨mem_iInter.mpr (fun k ↦ subset_closure (mem_iInter.mp hx.1 k)),hx.2⟩)
        ((isClosed_iInter (fun _ ↦ isClosed_closure)).sdiff (hW σ))
    apply subset_empty_iff.mp
    rintro x ⟨hx,hz⟩
    have hn := hb hx
    have hw : x ∈ W σ ∩ Z := by
      rw [htrace]
      exact ⟨mem_iInter.mpr (fun k ↦ (hPU _ (mem_iInter.mp hn.1 k)).resolve_left (fun e ↦ e hz)),hz⟩
    exact hn.2 hw.1
  let B : Set X := ⋃ σ,bad σ
  have hBc : IsClosed B := isClosed_iUnion_of_finite (fun _ ↦ isClosed_closure)
  have hBZ : ∀ x ∈ Z,x ∉ B := by
    intro x hx hxb
    obtain ⟨σ,hσ⟩ := mem_iUnion.mp hxb
    exact notMem_empty x (hbad σ ▸ (show x ∈ bad σ ∩ Z from ⟨hσ,hx⟩))
  refine ⟨fun j ↦ P j \ B,fun j ↦ (hPo j).sdiff hBc,?_,?_,?_⟩
  · intro x hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hPc hx)
    exact mem_iUnion.mpr ⟨j,hj,hBZ x hx⟩
  · exact fun j ↦ sdiff_subset.trans (hPs j)
  · intro σ x hx
    by_contra hn
    exact (mem_iInter.mp hx 0).2 (mem_iUnion.mpr
      ⟨σ,subset_closure ⟨mem_iInter.mpr (fun k ↦ (mem_iInter.mp hx k).1),hn⟩⟩)

end ANNS.ChapterII.OrderedCech.Comparison.Trace
