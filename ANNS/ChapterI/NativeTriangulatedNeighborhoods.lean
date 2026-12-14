module

public import ANNS.ChapterI.NativeTopologicalGoodCoverDimension

/-! # Compact sets have finite-cohomology neighborhoods in an actual triangulation

The neighborhood is the union of the finitely many actual open stars meeting
the given compact set. No finite cover, local frame or finiteness conclusion
is supplied separately.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function Bundle TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.NativeFixedIntegration
open BundleConnection

variable {ι M G : Type*} {n : ℕ} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M] [T2Space M] [SigmaCompactSpace M]
    [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : CousinData.Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := Fin n → ℝ)
      (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    {κ : Type*} (T : SimplicialStars.Triangulation M κ)

def triangulationStar (v : T.Vertex) : Opens M := ⟨T.openStar v,T.isOpen_openStar v⟩

omit [T2Space M] [SigmaCompactSpace M] in
theorem triangulationStar_intersection (s : Finset T.Vertex) (hs : s.Nonempty) :
    s.inf (triangulationStar T)=⊥ ∨ ContractibleSpace (s.inf (triangulationStar T) : Opens M) := by
  have he : ((s.inf (triangulationStar T) : Opens M) : Set M)=(⋂ v ∈ s,T.openStar v) := by
    rw [Opens.coe_finset_inf,Finset.inf_eq_iInf]
    rfl
  by_cases hne : (⋂ v ∈ s,T.openStar v).Nonempty
  · right
    change ContractibleSpace ↥((s.inf (triangulationStar T) : Opens M) : Set M)
    rw [he]
    exact T.intersection_contractible s hs hne
  · left
    apply Opens.ext
    rw [he]
    exact Set.not_nonempty_iff_eq_empty.mp hne

theorem finiteOn_triangulation_stars (s : Finset T.Vertex) :
    FiniteOn c hc A (s.sup (triangulationStar T)) :=
  finiteOn_topological_good_cover c hc A s (triangulationStar T)
    (fun t ht _ ↦ triangulationStar_intersection T t ht)

include T in
theorem exists_finite_cohomology_neighborhood {S : Set M} (hS : IsCompact S) :
    ∃ W : Opens M,S ⊆ W ∧ FiniteOn c hc A W := by
  classical
  let s := (T.finite_stars_meeting_compact hS).toFinset
  refine ⟨s.sup (triangulationStar T),?_,finiteOn_triangulation_stars c hc A T s⟩
  intro x hx
  obtain ⟨v,hv⟩ : ∃ v,x ∈ T.openStar v := by
    apply Set.mem_iUnion.mp
    rw [T.iUnion_openStar]
    trivial
  have hs : v ∈ s := by
    change v ∈ (T.finite_stars_meeting_compact hS).toFinset
    simp only [Set.Finite.mem_toFinset]
    exact ⟨x,hv,hx⟩
  exact (show triangulationStar T v ≤ s.sup (triangulationStar T) from Finset.le_sup hs) hv

end ANNS.NativeFixedIntegration
