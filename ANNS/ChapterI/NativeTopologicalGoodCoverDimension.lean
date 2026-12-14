module

public import ANNS.ChapterI.NativeOpenParallelCohomology
public import ANNS.ChapterI.NativeFiniteCoverDimension
public import ANNS.ChapterI.NativeGeneralIntegration
public import ANNS.ChapterI.TriangulatedGoodCover

/-! # I.8.49 and I.8.53: finite good covers without any chart-subordination input

Every nonempty finite intersection need only be topologically contractible.
The original flat bundle can be nontrivial on the ambient manifold. An actual
compact triangulation supplies such a finite cover by its actual open stars.
Existence of a triangulation remains an explicit input, not a new axiom.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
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

theorem finiteOn_contractible (U : Opens M) [ContractibleSpace U] : FiniteOn c hc A U :=
  NativeOpenFlat.contractible_finite c hc A U

theorem finiteOn_topological_good_cover {κ : Type*} (s : Finset κ) (U : κ → Opens M)
    (hgood : ∀ t : Finset κ,t.Nonempty → t ⊆ s → t.inf U=⊥ ∨ ContractibleSpace (t.inf U : Opens M)) :
    FiniteOn c hc A (s.sup U) := by
  apply finiteOn_finset c hc A s U
  intro t ht hs
  rcases hgood t ht hs with he | he
  · rw [he]
    exact finiteOn_bot c hc A
  · let := he
    exact finiteOn_contractible c hc A (t.inf U)

theorem global_finite_topological_good_cover {κ : Type*} (s : Finset κ) (U : κ → Opens M)
    (hgood : ∀ t : Finset κ,t.Nonempty → t ⊆ s → t.inf U=⊥ ∨ ContractibleSpace (t.inf U : Opens M))
    (hcover : s.sup U=⊤) (p : ℕ) : FiniteDimensional ℂ (FlatPrimalDeRham.Cohomology c hc A p) := by
  have hf := finiteOn_topological_good_cover c hc A s U hgood
  rw [hcover] at hf
  let := hf p
  exact FiniteDimensional.of_surjective (NativeOpenFlat.topCohomologyEquiv c hc A p).toLinearMap
    (NativeOpenFlat.topCohomologyEquiv c hc A p).surjective

theorem global_finite_triangulation [CompactSpace M] {κ : Type*}
    (T : SimplicialStars.Triangulation M κ) (p : ℕ) :
    FiniteDimensional ℂ (FlatPrimalDeRham.Cohomology c hc A p) := by
  classical
  let := T.finite_vertices
  let := Fintype.ofFinite T.Vertex
  let U (v : T.Vertex) : Opens M := ⟨T.openStar v,T.isOpen_openStar v⟩
  apply global_finite_topological_good_cover c hc A Finset.univ U _ _ p
  · intro t ht _
    have he : ((t.inf U : Opens M) : Set M)=(⋂ v ∈ t,T.openStar v) := by
      rw [Opens.coe_finset_inf,Finset.inf_eq_iInf]
      rfl
    by_cases hne : (⋂ v ∈ t,T.openStar v).Nonempty
    · right
      change ContractibleSpace ↥((t.inf U : Opens M) : Set M)
      rw [he]
      exact T.intersection_contractible t ht hne
    · left
      apply Opens.ext
      rw [he]
      exact Set.not_nonempty_iff_eq_empty.mp hne
  · apply top_unique
    intro x _
    obtain ⟨v,hv⟩ : ∃ v,x ∈ T.openStar v := by
      apply Set.mem_iUnion.mp
      rw [T.iUnion_openStar]
      trivial
    exact (show U v ≤ Finset.univ.sup U from Finset.le_sup (Finset.mem_univ v)) hv

theorem global_finite_triangulable [CompactSpace M] (h : SimplicialStars.Triangulable M) (p : ℕ) :
    FiniteDimensional ℂ (FlatPrimalDeRham.Cohomology c hc A p) := by
  obtain ⟨κ,⟨T⟩⟩ := h
  exact global_finite_triangulation c hc A T p

end ANNS.NativeFixedIntegration
