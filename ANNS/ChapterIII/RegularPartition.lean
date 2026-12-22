module

public import ANNS.ChapterIII.RegularCompactDomination

/-! # ANNS III.2.96. Countable subordinate partitions even when the regular locus is noncompact. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2270000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.RegularIntegration

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5600
open ANNS.ChapterIII ANNS.OneVariable ComplexTangent ComplexGeometry
open Set Filter Function Metric
open scoped Topology ContDiff Classical
open Oka.Second Oka.FiniteMap
variable {n m p k : ℕ} {A B U V Z : Set (H n)} {x z : H n}
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
open Positivity Bidegree Bidegree.Frame
open scoped Matrix
variable {W : Set (H n →L[ℂ] H p)} {L : H n →L[ℂ] H p} {M : H p →L[ℂ] H n}
open Slicing MeasureTheory
open scoped ENNReal
variable {X Y : Type} {S : Set X} {T : Set Y} {π : X → Y} {w : X → ℂ} {c : ℂ}
open ComplexGeometry.AnalyticGeometry.Integration
open Atlas.Paired
variable {r : ℝ} {g : X → H n}
variable {ι : Type} {v : X → ℝ} {d : ℝ}
variable [TopologicalSpace X] {e : OpenPartialHomeomorph X (Model p)}
    {G : H p → H n} {D : Set X}
open OrientedAtlasIntegral
variable {e : ι → OpenPartialHomeomorph X (Model p)} {u : ι → X → ℝ}
  {P Q : ι → Model p → ℝ} {b : ι → Model p → ℂ} {M : ℝ}
variable {κ : Type} {c : κ → OpenPartialHomeomorph X (Model p)}

/-- A countable locally finite partition with compact supports in the indicated
coordinate domains. We allow repeated charts, including charts with zero weight. -/
structure Division (c : κ → OpenPartialHomeomorph X (Model p)) where
  Index : Type
  countable : Countable Index
  point : Index → κ
  weight : Index → X → ℝ
  weights : Weights (fun i => c (point i)) weight
  finite : LocallyFinite (fun i => Function.support (weight i))
  one : ∀ x, HasSum (fun i => weight i x) 1

attribute [instance] Division.countable

namespace Division

theorem of_cover [LocallyCompactSpace X] [SigmaCompactSpace X] [T2Space X]
    (cover : ∀ x, ∃ i, x ∈ (c i).source) : Nonempty (Division c) := by
  choose q hq using cover
  choose D hD hd hi using fun x => exists_compact_subset (c (q x)).open_source (hq x)
  obtain ⟨V,hv,he⟩ := countable_cover_nhds_of_sigmaCompact
    (fun x => isOpen_interior.mem_nhds (hd x))
  have hU : (univ : Set X) ⊆ ⋃ i : V, interior (D i.val) := by
    rw [iUnion_subtype,he]
  obtain ⟨ρ,hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun i : V => interior (D i.val)) (fun _ => isOpen_interior) hU
  have hsum (x : X) : HasSum (fun i : V => ρ i x) 1 := by
    have h₁ : HasSum (fun i : V => ρ i x) (∑ i ∈ ρ.finsupport x, ρ i x) :=
      hasSum_sum_of_ne_finset_zero fun i h => by
        by_contra hn
        exact h ((ρ.mem_finsupport x).mpr hn)
    rwa [ρ.sum_finsupport (mem_univ x)] at h₁
  have ht (i : V) : tsupport (ρ i) ⊆ D i.val := (hρ i).trans interior_subset
  refine ⟨V,hv.to_subtype,fun i => q i.val,fun i => ρ i,?_,ρ.locallyFinite,hsum⟩
  refine ⟨fun i => (ρ i).continuous,?_,fun i => (ht i).trans (hi i.val),ρ.nonneg,?_⟩
  · exact fun i => (hD i.val).of_isClosed_subset (isClosed_tsupport _) (ht i)
  intro s x
  exact ((hsum x).summable.sum_le_tsum s (fun i _ => ρ.nonneg i x)).trans_eq
    (hsum x).tsum_eq

variable (P : Division c)

theorem active {D : Set X} (hd : IsCompact D) :
    ∃ s : Finset P.Index, (∀ i ∉ s, ∀ x ∈ D, P.weight i x = 0) ∧
      ∀ x ∈ D, ∑ i ∈ s, P.weight i x = 1 := by
  let h := P.finite.finite_nonempty_inter_compact hd
  have h0 (i) (hi : i ∉ h.toFinset) (x) (hx : x ∈ D) : P.weight i x = 0 := by
    by_contra he
    exact hi (h.mem_toFinset.mpr ⟨x,he,hx⟩)
  refine ⟨h.toFinset,h0,fun x hx => ?_⟩
  exact (tsum_eq_sum (fun i hi => h0 i hi x hx)).symm.trans (P.one x).tsum_eq

end Division

end ANNS.ChapterIII.RegularIntegration

