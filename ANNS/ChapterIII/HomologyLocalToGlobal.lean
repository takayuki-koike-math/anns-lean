module

public import ANNS.ChapterIII.HomologyCompactImages

/-! # Integral homology of locally contractible compact Hausdorff spaces -/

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

theorem near_of_locally_contractible (h : LocallyContractibleSpace X) (q : ℕ) : Near X q := by
  intro x V hv hx
  obtain ⟨W,hi,hw,hn⟩ := h x V (hv.mem_nhds hx)
  exact ⟨W,hw,null_image hi hn q⟩

theorem total_of_image (h : Image (univ : Set X) univ q) :
    Module.Finite ℤ (IntegralSingularHomology X q) := by
  have hh := (image_iff (subset_refl _) q).mp h
  rw [show TopCat.ofHom (ContinuousMap.inclusion (subset_refl (univ : Set X))) =
      𝟙 (TopCat.of (univ : Set X)) from rfl,CategoryTheory.Functor.map_id] at hh
  exact along (ANNS.AlgebraicTopology.singularHomologyIsoOfHomotopyEquiv
    (Homeomorph.Set.univ X).toHomotopyEquiv coeff.{0} q) hh.total

variable [LocallyCompactSpace X] [T2Space X]

theorem Captured.finite_union {I : Type} {D : I → Set X}
    (h : ∀ n,q = n+1 → AllCompact X n) (hd : ∀ i,IsOpen (D i))
    (hc : ∀ i,Captured q (D i) V) {s : Set I} (hs : s.Finite) :
    Captured q (⋃ i ∈ s,D i) V := by
  induction s,hs using Set.Finite.induction_on with
  | empty =>
    rw [biUnion_empty]
    exact Captured.empty q V
  | @insert i s _ _ ih =>
    rw [biUnion_insert]
    exact Captured.union h (hd i) (isOpen_biUnion fun j _ => hd j) (hc i) ih

theorem compact_step (h : ∀ n,q = n+1 → AllCompact X n) (k : Near X q) : AllCompact X q := by
  intro V hv K hk hi
  choose D hd he using fun x : K => k x.val V hv (hi x.property)
  have hu : K ⊆ ⋃ x,interior (D x) := fun y hy =>
    mem_iUnion.mpr ⟨⟨y,hy⟩,mem_interior_iff_mem_nhds.mpr (hd ⟨y,hy⟩)⟩
  obtain ⟨s,hs⟩ := hk.elim_finite_subcover _ (fun _ => isOpen_interior) hu
  exact Captured.finite_union (D:=fun x => interior (D x)) h (fun _ => isOpen_interior)
    (fun i => Captured.of_image ((he i).left interior_subset)) s.finite_toSet _ hk hs

theorem compact_image (h : ∀ m ≤ q,Near X m) : AllCompact X q := by
  induction q with
  | zero => exact compact_step (by simp) (h 0 le_rfl)
  | succ n ih =>
    apply compact_step _ (h _ le_rfl)
    rintro m hm
    have e : m = n := by omega
    subst m
    exact ih fun i hi => h i (hi.trans (Nat.le_succ _))

theorem compact_image_lc (h : LocallyContractibleSpace X) (q : ℕ) : AllCompact X q :=
  compact_image fun _ _ => near_of_locally_contractible h _

omit [LocallyCompactSpace X] in
theorem compact_finite [CompactSpace X] (h : ∀ m ≤ q,Near X m) :
    Module.Finite ℤ (IntegralSingularHomology X q) :=
  total_of_image (compact_image h _ isOpen_univ _ isCompact_univ (subset_refl _))

omit [LocallyCompactSpace X] in
theorem locally_contractible [CompactSpace X] (h : LocallyContractibleSpace X) :
    FiniteGroups X := fun _ => compact_finite (fun _ _ => near_of_locally_contractible h _)

end ANNS.ChapterIII.FiniteHomology
