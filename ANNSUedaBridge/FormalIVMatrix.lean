module

public import ANNSUedaBridge.FormalIVInterior
public import ANNSUedaBridge.FormalIVColumns
public import ANNS.ChapterIII.StalkCoherenceCriterion

/-! # ANNS IV.2.15. A finite matrix of relations on a common interior -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Filter Topology
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open ANNS.ChapterIV.JetTopology
open FormalPrinciple.Change

namespace Compact
variable {R : LocRingSpC} {K L M : Set R.space} {U V : Opens R.space} {x : R.space}
open Intrinsic

theorem relation_matrix {D : Type} [CommRing D] {n k : ℕ}
    {a : Fin n → D} {v : Fin k → Fin n → D}
    (h : Submodule.span D (range v) = (row a).ker) :
    Generates a v where
  relations j := by
    have hm : v j ∈ Submodule.span D (range v) :=
      Submodule.subset_span (show v j ∈ range v from ⟨j,rfl⟩)
    rw [h,LinearMap.mem_ker,row_apply] at hm
    exact (Finset.sum_congr rfl (fun i _ => mul_comm (v j i) (a i))).trans hm
  spans x hx := by
    have hm : x ∈ (row a).ker := by
      rw [LinearMap.mem_ker,row_apply]
      exact (Finset.sum_congr rfl (fun i _ => mul_comm (a i) (x i))).trans hx
    rw [← h] at hm
    obtain ⟨b,hb⟩ := (Submodule.mem_span_range_iff_exists_fun D).mp hm
    refine ⟨b,fun i => ?_⟩
    have e := congrFun hb i
    rw [Finset.sum_apply] at e
    exact e

/-- Over the interior of one compactum choose a single matrix of sections
whose germs generate the full relation module simultaneously. -/
theorem local_matrix (h : IsFormal R) (i : K ⊆ (U : Set R.space))
    (noeth : IsNoetherianRing (B R K))
    (flat : ∀ y (hy : y ∈ interior K), (atPoint h hy).Flat)
    {n : ℕ} (s : Fin n → Ringed.Sections R.space U) :
    ∃ (k : ℕ) (v : Fin k → Fin n → Ringed.Sections R.space (insideOpen K)),
      ∀ y (hy : y ∈ interior K), Generates
        (fun j => germAt R (i (interior_subset hy)) (s j))
        (fun t j => germAt R (U := insideOpen K) hy (v t j)) := by
  let a := toCompact i ∘ s
  obtain ⟨k,v,hv⟩ := finite_columns a
  refine ⟨k,fun t j => toOpen h (U := insideOpen K) interior_subset (v t j),?_⟩
  intro y hy
  have he : atPoint h hy ∘ a = (fun j => germAt R (i (interior_subset hy)) (s j)) :=
    funext fun j => atPoint_open h hy i (s j)
  have ht := columns_ker (flat y hy) hv
  rw [he] at ht
  exact relation_matrix (v := fun t => atPoint h hy ∘ v t) ht

theorem relation_on (h : IsFormal R) (i : K ⊆ (U : Set R.space))
    (noeth : IsNoetherianRing (B R K)) (hx : x ∈ interior K)
    (flat : ∀ y (hy : y ∈ interior K), (atPoint h hy).Flat)
    {n : ℕ} (s : Fin n → Ringed.Sections R.space U) :
    LocalRelations R s x := by
  obtain ⟨k,v,hv⟩ := local_matrix h i noeth flat s
  exact ⟨insideOpen K,fun _ hy => i (interior_subset hy),hx,Fin k,inferInstance,v,hv⟩

end Compact

end ANNS.ChapterIV.SteinLimit
