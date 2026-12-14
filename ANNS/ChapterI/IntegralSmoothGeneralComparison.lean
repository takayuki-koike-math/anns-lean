module

public import ANNS.ChapterI.IntegralSmoothChartComparison
public import ANNS.ChapterI.SmoothSingularGeneralComparison
public import ANNS.ChapterI.IntegerHomologyDetection

/-! # I.8.41: the actual smooth/ordinary integer homology comparison

Divisible coefficient groups give the genuine cochain restriction
isomorphism on every manifold and every open set. Applying Q/Z and
mathlib's character detection proves the actual integer homology map
bijective, including torsion. No triangulation or smoothing theorem is
an input: the proof uses the constructed smooth-preserving subdivisions,
explicit affine contractions in convex charts, and exact Cech rows.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open CategoryTheory TopologicalSpace Set
open scoped Simplicial Manifold ContDiff

namespace ANNS.Integral.SmoothSingular
open ANNS.SmoothSingular ANNS.Integral.SimplicialCochains NativeCechForms

universe u v w
variable (F : Type w) [AddCommGroup F] [DivisibleBy F ℤ]
    (E : Type v) (M : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

theorem general_open_ordinary_restriction_bijective (W : Opens M) (q : ℕ) :
    Function.Bijective (cohomologyPullback F (ordinarySubsetMap (E := E) (W : Set M)) q) := by
  apply ordinary_comparison_of_relative_cover F E M W (chartDomainCover E M W)
    (fun _ _ hx ↦ hx.1) (fun x hx ↦ ⟨x,hx,mem_chart_source E x⟩) _ q
  intro p t k
  apply chart_ordinary_restriction_bijective F (chartAt E (t 0))
    contMDiffOn_chart contMDiffOn_chart_symm (intersection (chartDomainCover E M W) t) _ k
  intro x hx
  exact (hx 0).2

theorem general_ordinary_restriction_bijective (q : ℕ) :
    Function.Bijective (cohomologyPullback F (subcomplex E M).ι q) := by
  let U := chartDomainCover E M ⊤
  have hcover : ∀ x,∃ i,x ∈ (U i : Set M) := fun x ↦ ⟨x,Set.mem_univ x,mem_chart_source E x⟩
  apply cohomologyPullback_bijective_of_restriction_square F
    (SmoothSubdivision.cover E M (fun i ↦ (U i : Set M))).ι
    (SmallSingular.cover M (fun i ↦ (U i : Set M))).ι
    (SimplicialOpen.smallComparison (subcomplex E M).ι U) (subcomplex E M).ι rfl q
    (cohomologyPullback_bijective_of_homology F _ q
      (SmoothSubdivision.inclusion_homology_bijective E M (fun i ↦ (U i : Set M))
        (fun i ↦ (U i).isOpen) hcover q))
    (cohomologyPullback_bijective_of_homology F _ q
      (SmallSingular.inclusion_homology_bijective M (fun i ↦ (U i : Set M))
        (fun i ↦ (U i).isOpen) hcover q))
  exact SimplicialOpen.small_comparison_bijective F (subcomplex E M).ι U
    (fun _ t k ↦ general_open_ordinary_restriction_bijective F E M (intersection U t) k) q

omit [DivisibleBy F ℤ] in
theorem integer_open_homology_bijective (W : Opens M) (q : ℕ) :
    Function.Bijective (SSet.homologyMap (ordinarySubsetMap (E := E) (W : Set M))
      (ModuleCat.of ℤ (ULift.{u} ℤ)) q).hom :=
  homologyMap_bijective_of_character_pullback _ q
    (general_open_ordinary_restriction_bijective CharacterCoefficient E M W q)

omit [DivisibleBy F ℤ] in
theorem integer_homology_bijective (q : ℕ) :
    Function.Bijective (SSet.homologyMap (subcomplex E M).ι
      (ModuleCat.of ℤ (ULift.{u} ℤ)) q).hom :=
  homologyMap_bijective_of_character_pullback _ q
    (general_ordinary_restriction_bijective CharacterCoefficient E M q)

def integerHomologyEquiv (q : ℕ) :
    (integerComplex (simplicial E M)).homology q ≃ₗ[ℤ]
      (integerComplex (SmallSingular.singular M)).homology q :=
  LinearEquiv.ofBijective (SSet.homologyMap (subcomplex E M).ι
    (ModuleCat.of ℤ (ULift.{u} ℤ)) q).hom (integer_homology_bijective E M q)

theorem integerHomologyEquiv_apply (q : ℕ)
    (x : (integerComplex (simplicial E M)).homology q) :
    integerHomologyEquiv E M q x=(SSet.homologyMap (subcomplex E M).ι
      (ModuleCat.of ℤ (ULift.{u} ℤ)) q).hom x := rfl

end ANNS.Integral.SmoothSingular
