module

public import ANNS.ChapterIII.FiberOverlapExtension

/-! # ANNS III.2.206. Finite relatively compact refinements and circle bounds -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.FiberExpansion.Overlap

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200
open ANNS.ChapterII OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open Set Function
open scoped Topology
attribute [local instance] OrderedCech.has_ext
open UedaEstimate UedaEstimate.Cech
variable {X : TopCat.{0}} {I J G : Type} [AddCommGroup G]
variable {U : I → Opens X} {V : J → Opens X}
variable {a b : Edges U Torus} {f g : I → X → ℂ}
open Laurent ComplexGeometry Filter
variable {A D : Opens ℂ} {W Z : Opens X} {B : Atlas X} {x : X} {w : ℂ}
variable {F G : X → ℂ → ℂ} {s t : I → X → ℂ → ℂ} {n : ℤ}
variable {F₁ F₂ : I → I → X → ℂ → ℂ} {l : I → I → X → ℂ}
variable {b₀ : ℤ → I → X → ℂ}

structure Shrink (U : I → Opens X) where
  Index : Type
  finite : Finite Index
  patch : Index → Opens X
  total : iSup patch = ⊤
  toCover : OrderedCech.Refinement U patch
  small : ∀ i, closure (patch i : Set X) ⊆ (U (toCover.index i) : Set X)

theorem shrink [CompactSpace X] [T2Space X] (hu : iSup U = ⊤) : Nonempty (Shrink U) := by
  have hx (x : X) : ∃ i, ∃ W : Opens X, x ∈ W ∧ closure (W : Set X) ⊆ (U i : Set X) := by
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (show x ∈ iSup U by rw [hu];trivial)
    obtain ⟨K,hk,ck,k⟩ := exists_mem_nhds_isClosed_subset ((U i).isOpen.mem_nhds hi)
    exact ⟨i,⟨interior K,isOpen_interior⟩,mem_interior_iff_mem_nhds.mpr hk,
      (closure_minimal interior_subset ck).trans k⟩
  choose tag P hp hs using hx
  obtain ⟨J,hJ⟩ := isCompact_univ.elim_finite_subcover (fun y => (P y : Set X))
    (fun y => (P y).isOpen) (fun y _ => Set.mem_iUnion.mpr ⟨y,hp y⟩)
  refine ⟨⟨↥J,inferInstance,fun y => P y.val,?_,
    ⟨fun y => tag y.val,fun y => subset_closure.trans (hs y.val)⟩,fun y => hs y.val⟩⟩
  apply top_unique
  intro y _
  obtain ⟨z,hz,d⟩ := Set.mem_iUnion₂.mp (hJ (mem_univ y))
  exact Opens.mem_iSup.mpr ⟨⟨z,hz⟩,d⟩

namespace Shrink

variable (Q : Shrink U)

abbrev tag := Q.toCover.index

theorem inside (i : Q.Index) : Q.patch i ≤ U (Q.tag i) := Q.toCover.le i

theorem member (x : X) : ∃ i, x ∈ Q.patch i :=
  Opens.mem_iSup.mp (by rw [Q.total];trivial)

theorem bound [CompactSpace X] (hf : Pairwise B U A F₁) (p : Radial A)
    {R : ℝ} (r : Radius A R) :
    ∃ M : ℝ, 0 < M ∧ ∀ i j : Q.Index, ∀ x, x ∈ Q.patch i → x ∈ Q.patch j →
      ∀ z ∈ Loop R, ‖F₁ (Q.tag i) (Q.tag j) x z‖ ≤ M := by
  let K (i : Q.Index) := closure (Q.patch i : Set X)
  have e (i j : Q.Index) : ∃ M : ℝ, ∀ x ∈ (K i ∩ K j) ×ˢ Loop R,
      ‖uncurry (F₁ (Q.tag i) (Q.tag j)) x‖ ≤ M := by
    have h : IsCompact (K i ∩ K j) := (isClosed_closure.inter isClosed_closure).isCompact
    apply (h.prod (isCompact_sphere _ _)).exists_bound_of_continuousOn
    exact (hf _ _).continuous.mono (fun _ k =>
      ⟨⟨Q.small i k.1.1,Q.small j k.1.2⟩,p.circle r k.2⟩)
  choose C hC using e
  let _ := Q.finite
  obtain ⟨M,d⟩ := (Set.finite_range (uncurry C)).exists_le
  refine ⟨max M 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),?_⟩
  intro i j x hi hj z hz
  exact (hC i j (x,z) ⟨⟨subset_closure hi,subset_closure hj⟩,hz⟩).trans
    ((d _ ⟨(i,j),rfl⟩).trans (le_max_left _ _))

end Shrink

end ANNS.ChapterIII.FiberExpansion.Overlap
