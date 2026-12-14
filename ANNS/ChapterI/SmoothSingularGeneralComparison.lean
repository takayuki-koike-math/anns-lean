module

public import ANNS.ChapterI.SmoothSingularChartComparison
public import ANNS.ChapterI.SmallSingularOpenCover

/-! # Actual smooth/ordinary singular comparison on general smooth manifolds

Every open subset is covered by its intersections with the actual chart
sources. Finite intersections remain inside one smooth chart, and need
not be contractible. Relative subdivision and the proved local-to-global
comparison give the actual inclusion isomorphism without a good cover,
triangulation, smoothing theorem, or comparison theorem as an input.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory TopologicalSpace Set
open scoped Simplicial Manifold ContDiff

namespace ANNS.SmoothSingular
open SimplicialCochains NativeCechForms

universe u v
variable (E : Type v) (M : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

def chartDomainCover (W : Opens M) (x : M) : Opens M :=
  W ⊓ ⟨(chartAt E x).source,(chartAt E x).open_source⟩

theorem general_open_ordinary_restriction_bijective (W : Opens M) (q : ℕ) :
    Function.Bijective (cohomologyPullback ℂ (ordinarySubsetMap (E := E) (W : Set M)) q) := by
  apply ordinary_comparison_of_relative_cover E M W (chartDomainCover E M W)
    (fun _ _ hx ↦ hx.1) (fun x hx ↦ ⟨x,hx,mem_chart_source E x⟩) _ q
  intro p t k
  apply chart_ordinary_restriction_bijective (chartAt E (t 0))
    contMDiffOn_chart contMDiffOn_chart_symm (intersection (chartDomainCover E M W) t) _ k
  intro x hx
  exact (hx 0).2

def generalOpenOrdinaryEquiv (W : Opens M) (q : ℕ) :
    Cohomology (SmallSingular.inSubset M (W : Set M) : SSet) ℂ q ≃ₗ[ℂ]
      Cohomology (subsetSimplicial E M (W : Set M)) ℂ q :=
  LinearEquiv.ofBijective (cohomologyPullback ℂ (ordinarySubsetMap (E := E) (W : Set M)) q)
    (general_open_ordinary_restriction_bijective E M W q)

theorem general_ordinary_restriction_bijective (q : ℕ) :
    Function.Bijective (cohomologyPullback ℂ (subcomplex E M).ι q) := by
  let U := chartDomainCover E M ⊤
  have hcover : ∀ x,∃ i,x ∈ (U i : Set M) := fun x ↦ ⟨x,Set.mem_univ x,mem_chart_source E x⟩
  apply cohomologyPullback_bijective_of_restriction_square ℂ
    (SmoothSubdivision.cover E M (fun i ↦ (U i : Set M))).ι
    (SmallSingular.cover M (fun i ↦ (U i : Set M))).ι
    (SimplicialOpen.smallComparison (subcomplex E M).ι U) (subcomplex E M).ι rfl q
    (SmoothSubdivision.restriction_bijective E M (fun i ↦ (U i : Set M)) (fun i ↦ (U i).isOpen) hcover ℂ q)
    (cohomologyPullback_bijective_of_homology ℂ _ q
      (SmallSingular.inclusion_homology_bijective M (fun i ↦ (U i : Set M)) (fun i ↦ (U i).isOpen) hcover q))
  exact SimplicialOpen.small_comparison_bijective (subcomplex E M).ι U
    (fun _ t k ↦ general_open_ordinary_restriction_bijective E M (intersection U t) k) q

def generalOrdinaryRestrictionEquiv (q : ℕ) :
    Cohomology (SmallSingular.singular M) ℂ q ≃ₗ[ℂ] Cohomology (simplicial E M) ℂ q :=
  LinearEquiv.ofBijective (cohomologyPullback ℂ (subcomplex E M).ι q)
    (general_ordinary_restriction_bijective E M q)

theorem generalOrdinaryRestrictionEquiv_apply (q : ℕ) (x : Cohomology (SmallSingular.singular M) ℂ q) :
    generalOrdinaryRestrictionEquiv E M q x=cohomologyPullback ℂ (subcomplex E M).ι q x := rfl

def ordinarySmoothEquiv (q : ℕ) : AlgebraicTopology.SingularCohomology M ℂ q ≃ₗ[ℂ]
    Cohomology (simplicial E M) ℂ q :=
  (AlgebraicTopology.singularFunctionCohomologyEquiv M ℂ q).symm.trans
    (generalOrdinaryRestrictionEquiv E M q)

end ANNS.SmoothSingular
