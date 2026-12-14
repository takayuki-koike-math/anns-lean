module

public import ANNS.ChapterI.ChartDeRhamComparison
public import ANNS.ChapterI.ContractibleOpenDeRham

/-! # I.8.43--45 for actual manifold forms in a global chart

The primitive is transported from the proved radial integral, or from the
proved smoothed topological contraction. All conclusions concern the actual
manifold exterior derivative and its quotient, not a surrogate complex.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Bundle
open scoped Manifold ContDiff

namespace ANNS.ChartOpenForms
open ChartScalarReconstruction

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))
    (c : OpenPartialHomeomorph M E)
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M) (hs : c.source=univ) {p : ℕ}

def radialPrimitive (hstar : StarConvex ℝ 0 c.target) (η : ManifoldDeRham.Space A (p+1)) :
    ManifoldDeRham.Space A p :=
  (equiv A c hc hs).symm
    (OpenEuclideanForms.radialPrimitive (targetOpen c) hstar (equiv A c hc hs η))

theorem d_radialPrimitive (hstar : StarConvex ℝ 0 c.target)
    (η : ManifoldDeRham.Space A (p+1)) (hη : ManifoldDeRham.d A (p+1) η=0) :
    ManifoldDeRham.d A p (radialPrimitive A c hc hs hstar η)=η := by
  apply (equiv A c hc hs).injective
  change equiv A c hc hs (ManifoldExteriorDerivative.smoothDCLM A _)=_
  rw [equiv_d]
  unfold radialPrimitive
  rw [LinearEquiv.apply_symm_apply]
  apply OpenEuclideanForms.d_radialPrimitive
  rw [← equiv_d,show ManifoldExteriorDerivative.smoothDCLM A η=0 from hη,map_zero]

include hc hs in
theorem star_positive_subsingleton (hstar : StarConvex ℝ 0 c.target) :
    Subsingleton (ManifoldDeRham.Cohomology A (p+1)) := by
  let : Subsingleton (OpenEuclideanForms.PositiveCohomology (F := ℂ) (targetOpen c) p) :=
    OpenEuclideanForms.positiveCohomology_subsingleton (targetOpen c) hstar
  exact ((cohomologyEquiv A c hc hs (p+1)).trans
    (OpenDeRham.positiveEquiv (F := ℂ) (targetOpen c) p)).injective.subsingleton

def zeroCohomologyEquiv (hconn : IsPreconnected c.target) (a : E) (ha : a ∈ c.target) :
    ManifoldDeRham.Cohomology A 0 ≃ₗ[ℂ] ℂ :=
  (cohomologyEquiv A c hc hs 0).trans ((OpenDeRham.zeroEquiv (targetOpen c)).trans
    (OpenEuclideanForms.zeroEquiv (targetOpen c) hconn a ha))

theorem zeroCohomologyEquiv_apply (hconn : IsPreconnected c.target) (a : E) (ha : a ∈ c.target)
    (η : ManifoldDeRham.cycles A 0) :
    zeroCohomologyEquiv A c hc hs hconn a ha (ManifoldDeRham.classOf A 0 η)=
      ManifoldSimplexCurrents.scalarForm A η.val (c.symm a) (fun i : Fin 0 ↦ i.elim0) := by
  change toOpenForm c hc A η.val a (fun i : Fin 0 ↦ i.elim0)=_
  rw [toOpenForm_apply c hc A η.val ha]
  unfold ManifoldExteriorDerivative.coordinate
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1
  exact Subsingleton.elim _ _

variable [hcontract : ContractibleSpace (targetOpen c)]

include hc hs hcontract in
theorem contractible_primitive (η : ManifoldDeRham.Space A (p+1))
    (hη : ManifoldDeRham.d A (p+1) η=0) :
    ∃ β : ManifoldDeRham.Space A p,ManifoldDeRham.d A p β=η := by
  have hclosed : OpenEuclideanForms.d (targetOpen c) (equiv A c hc hs η)=0 := by
    rw [← equiv_d,show ManifoldExteriorDerivative.smoothDCLM A η=0 from hη,map_zero]
  obtain ⟨β,hβ⟩ := OpenEuclideanForms.contractible_primitive (targetOpen c) _ hclosed
  refine ⟨(equiv A c hc hs).symm β,?_⟩
  apply (equiv A c hc hs).injective
  change equiv A c hc hs (ManifoldExteriorDerivative.smoothDCLM A _)=_
  rw [equiv_d,LinearEquiv.apply_symm_apply,hβ]

include hc hs hcontract in
theorem contractible_positive_subsingleton : Subsingleton (ManifoldDeRham.Cohomology A (p+1)) := by
  let : Subsingleton (OpenEuclideanForms.PositiveCohomology (F := ℂ) (targetOpen c) p) :=
    OpenEuclideanForms.contractible_positive_cohomology (targetOpen c)
  exact ((cohomologyEquiv A c hc hs (p+1)).trans
    (OpenDeRham.positiveEquiv (F := ℂ) (targetOpen c) p)).injective.subsingleton

end ANNS.ChartOpenForms
