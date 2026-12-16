module

public import Oka.AbGlue
public import Oka.PatchInduction

/-! Ambient open sets and shrinking neighbourhoods of a compact overlap. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Cartan
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1650000
variable {V : Type} [TopologicalSpace V] {D : Opens V} {K A B : Set V} {U W : Opens D}


def region {D : Opens V} (U : Opens D) : Set V := Subtype.val '' (U : Set D)

theorem region_open (U : Opens D) : IsOpen (region U) :=
  D.isOpen.isOpenMap_subtypeVal _ U.isOpen

theorem mem_region {x : D} : x.val ∈ region U ↔ x ∈ U :=
  ⟨by rintro ⟨y,hy,h⟩; rwa [← show y = x from Subtype.ext h],fun hx => ⟨x,hx,rfl⟩⟩

theorem region_sub (U : Opens D) : region U ⊆ (D : Set V) := by
  rintro _ ⟨x,_,rfl⟩
  exact x.property

@[simp] theorem region_top (D : Opens V) : region (⊤ : Opens D) = (D : Set V) :=
  Subset.antisymm (region_sub _) (fun x hx => ⟨⟨x,hx⟩,trivial,rfl⟩)

theorem region_mono (h : U ≤ W) : region U ⊆ region W := image_mono h

theorem region_le (h : region U ⊆ region W) : U ≤ W :=
  fun _ hx => mem_region.mp (h (mem_region.mpr hx))

theorem region_inf (U W : Opens D) : region (U ⊓ W) = region U ∩ region W := by
  apply Subset.antisymm (subset_inter (region_mono inf_le_left) (region_mono inf_le_right))
  rintro _ ⟨⟨x,hx,rfl⟩,hy⟩
  exact ⟨x,⟨hx,mem_region.mp hy⟩,rfl⟩

theorem region_sup (U W : Opens D) : region (U ⊔ W) = region U ∪ region W :=
  image_union _ _ _

def inside (D : Opens V) (S : Set V) : Opens D :=
  ⟨Subtype.val ⁻¹' interior S,isOpen_interior.preimage continuous_subtypeVal⟩

theorem region_inside (D : Opens V) (S : Set V) : region (inside D S) ⊆ S := by
  rintro _ ⟨x,hx,rfl⟩
  exact interior_subset hx

theorem inside_near {S : Set V} (hD : K ⊆ D) (h : ∀ x ∈ K, S ∈ 𝓝 x) :
    K ⊆ region (inside D S) :=
  fun x hx => ⟨⟨x,hD hx⟩,mem_interior_iff_mem_nhds.mpr (h x hx),rfl⟩

theorem shrink_overlap [T2Space V] [NormalSpace V] (a : IsCompact A) (b : IsCompact B)
    (u : A ⊆ region U) (w : B ⊆ region W) {G : Opens D} (g : A ∩ B ⊆ region G) :
    ∃ P Q : Opens D, A ⊆ region P ∧ B ⊆ region Q ∧ P ≤ U ∧ Q ≤ W ∧ P ⊓ Q ≤ G := by
  have hd : Disjoint (A ∩ (region G)ᶜ) (B ∩ (region G)ᶜ) :=
    disjoint_left.mpr (fun _ ha hb => ha.2 (g ⟨ha.1,hb.1⟩))
  obtain ⟨L,M,hl,hm,al,bm,dl⟩ := normal_separation
    (a.isClosed.inter (region_open G).isClosed_compl)
    (b.isClosed.inter (region_open G).isClosed_compl) hd
  refine ⟨U ⊓ inside D (L ∪ region G),W ⊓ inside D (M ∪ region G),?_,?_,
    inf_le_left,inf_le_left,?_⟩
  · rw [region_inf]
    refine subset_inter u (inside_near (u.trans (region_sub U)) (fun x hx =>
      (hl.union (region_open G)).mem_nhds ?_))
    exact or_iff_not_imp_right.mpr (fun h => al ⟨hx,h⟩)
  · rw [region_inf]
    refine subset_inter w (inside_near (w.trans (region_sub W)) (fun x hx =>
      (hm.union (region_open G)).mem_nhds ?_))
    exact or_iff_not_imp_right.mpr (fun h => bm ⟨hx,h⟩)
  · intro x hx
    apply mem_region.mp
    rcases region_inside D (L ∪ region G) (mem_region.mpr hx.1.2) with h|h
    · rcases region_inside D (M ∪ region G) (mem_region.mpr hx.2.2) with k|k
      · exact (disjoint_left.mp dl h k).elim
      · exact k
    · exact h

end Oka.Cartan
