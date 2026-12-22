module

public import ANNS.ChapterIII.HomologyInclusion

/-! # The image of homology supported on compact subsets -/

@[expose] public section
noncomputable section

set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4300
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

open Set Filter Function Metric Topology TopologicalSpace
open scoped Classical Topology
namespace ANNS.ChapterIII.FiniteHomology

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open ANNS.AlgebraicTopology MayerVietoris SmallSingular
open scoped Simplicial

variable {X : Type} [TopologicalSpace X] {A B U V W K : Set X} {q : ℕ}

/-- Local hypothesis in just one degree, with no control on intersections. -/
def Near (X : Type) [TopologicalSpace X] (q : ℕ) : Prop :=
  ∀ (x : X) (V : Set X),IsOpen V → x ∈ V → ∃ W ∈ 𝓝 x,Image W V q

/-- Every compact subset of U contributes a finitely generated group
of classes in V. The inclusion U ⊆ V itself need not have finite image. -/
def Captured (q : ℕ) (U V : Set X) : Prop :=
  ∀ K : Set X,IsCompact K → K ⊆ U → Image K V q

def AllCompact (X : Type) [TopologicalSpace X] (q : ℕ) : Prop :=
  ∀ V : Set X,IsOpen V → Captured q V V

theorem Captured.of_image (h : Image U V q) : Captured q U V :=
  fun _ _ i => h.left i

theorem Captured.empty (q : ℕ) (V : Set X) : Captured q ∅ V :=
  of_image (Image.empty V q)

variable [LocallyCompactSpace X] [T2Space X]

theorem split_cover (ha : IsOpen A) (hb : IsOpen B) (hk : IsCompact K) (hs : K ⊆ A ∪ B) :
    ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧
      IsCompact (closure U) ∧ IsCompact (closure V) ∧
      closure U ⊆ A ∧ closure V ⊆ B ∧ K ⊆ U ∪ V := by
  have hu : K \ B ⊆ A := fun _ hx => (hs hx.1).resolve_right hx.2
  obtain ⟨U,ho,hi,hl,hc⟩ := exists_open_between_and_isCompact_closure (hk.diff hb) ha hu
  have hv : K \ U ⊆ B := by
    intro x hx
    by_contra hn
    exact hx.2 (hi ⟨hx.1,hn⟩)
  obtain ⟨V,ho',hi',hl',hc'⟩ := exists_open_between_and_isCompact_closure (hk.diff ho) hb hv
  refine ⟨U,V,ho,ho',hc,hc',hl,hl',?_⟩
  intro x hx
  exact or_iff_not_imp_left.mpr fun hh => hi' ⟨hx,hh⟩

/-- Two nested pairs of opens suffice. The lower degree is used only
on the image from their smaller overlap to the larger one. -/
theorem Captured.union (h : ∀ n,q = n+1 → AllCompact X n)
    (ha : IsOpen A) (hb : IsOpen B) (a : Captured q A W) (b : Captured q B W) :
    Captured q (A ∪ B) W := by
  intro K hk hs
  obtain ⟨U,V,hu,hv,hk₁,hk₂,hl,hr,hi⟩ := split_cover ha hb hk hs
  obtain ⟨U',hu',hu₁,hu₂,hc⟩ := exists_open_between_and_isCompact_closure hk₁ ha hl
  obtain ⟨V',hv',hv₁,hv₂,hd⟩ := exists_open_between_and_isCompact_closure hk₂ hb hr
  apply Image.left _ hi
  apply Image.union (subset_closure.trans hu₁) (subset_closure.trans hv₁) hu hv
    ((a _ hc hu₂).left subset_closure) ((b _ hd hv₂).left subset_closure)
  intro n hn
  have hh := h n hn _ (hu'.inter hv') _ (hk₁.inter_right (isClosed_closure (s:=V)))
    (inter_subset_inter hu₁ hv₁)
  exact hh.left (inter_subset_inter subset_closure subset_closure)

end ANNS.ChapterIII.FiniteHomology
