module

public import ANNS.ChapterI.SmoothSingularPeriodNaturality
public import ANNS.ChapterI.SmoothSingularDeRhamComparison
public import ANNS.ChapterI.SimplicialCohomologyHomotopy

/-! # I.8.42 for arbitrary continuous homotopies of scalar manifold maps

Both endpoint maps are smooth. The homotopy is merely continuous.
The actual pullbacks agree by naturality of integration and the proved
ordinary singular comparison; no smoothing of that homotopy is assumed.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Bundle CategoryTheory
open scoped ContDiff Manifold

namespace ANNS.SmoothSingular
open SimplicialCochains

universe u v w
variable {E : Type v} {V : Type w} {M N : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [TopologicalSpace N] [ChartedSpace V N] [IsManifold 𝓘(ℝ,V) ∞ N]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))
    (D : SmoothBundle.AdaptedCenters (E := V) (Fin 1 → ℂ) (Trivial N (Fin 1 → ℂ)))

def ordinaryFunctionPeriod (p : ℕ) : ManifoldDeRham.Cohomology A p →ₗ[ℂ]
    Cohomology (SmallSingular.singular M) ℂ p :=
  (generalOrdinaryRestrictionEquiv E M p).symm.toLinearMap.comp (periodCohomology A p)

theorem ordinaryFunctionPeriod_restriction (p : ℕ) (x : ManifoldDeRham.Cohomology A p) :
    generalOrdinaryRestrictionEquiv E M p (ordinaryFunctionPeriod A p x)=periodCohomology A p x :=
  (generalOrdinaryRestrictionEquiv E M p).apply_symm_apply _

theorem ordinaryFunctionPeriod_pullback (f : N → M) (hf : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,E) ∞ f)
    (p : ℕ) (x : ManifoldDeRham.Cohomology A p) :
    ordinaryFunctionPeriod D p (ManifoldDeRham.pullback A D f hf p x)=
      cohomologyPullback ℂ (TopCat.toSSet.map (TopCat.ofHom ⟨f,hf.continuous⟩)) p
        (ordinaryFunctionPeriod A p x) := by
  apply (generalOrdinaryRestrictionEquiv V N p).injective
  rw [ordinaryFunctionPeriod_restriction]
  change periodCohomology D p (ManifoldDeRham.pullback A D f hf p x)=
    cohomologyPullback ℂ (subcomplex V N).ι p
      (cohomologyPullback ℂ (TopCat.toSSet.map (TopCat.ofHom ⟨f,hf.continuous⟩)) p
        (ordinaryFunctionPeriod A p x))
  rw [← cohomologyPullback_comp,← simplicialMap_inclusion f hf,cohomologyPullback_comp]
  change periodCohomology D p (ManifoldDeRham.pullback A D f hf p x)=
    cohomologyPullback ℂ (simplicialMap f hf) p
      (generalOrdinaryRestrictionEquiv E M p (ordinaryFunctionPeriod A p x))
  rw [ordinaryFunctionPeriod_restriction]
  exact periodCohomology_pullback A D f hf p x

variable [T2Space M] [SigmaCompactSpace M]

theorem ordinaryFunctionPeriod_bijective (p : ℕ) : Function.Bijective (ordinaryFunctionPeriod A p) :=
  (generalOrdinaryRestrictionEquiv E M p).symm.bijective.comp (periodCohomology_bijective A p)

end ANNS.SmoothSingular

namespace ANNS.ManifoldDeRham

universe u v w
variable {E : Type v} {V : Type w} {M N : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [TopologicalSpace N] [ChartedSpace V N] [IsManifold 𝓘(ℝ,V) ∞ N]
    [T2Space N] [SigmaCompactSpace N]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))
    (D : SmoothBundle.AdaptedCenters (E := V) (Fin 1 → ℂ) (Trivial N (Fin 1 → ℂ)))
    (f g : N → M) (hf : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,E) ∞ f) (hg : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,E) ∞ g)

theorem pullback_continuousHomotopy
    (H : ContinuousMap.Homotopy (⟨f,hf.continuous⟩ : C(N,M)) ⟨g,hg.continuous⟩)
    (p : ℕ) (x : Cohomology A p) : pullback A D f hf p x=pullback A D g hg p x := by
  apply (SmoothSingular.ordinaryFunctionPeriod_bijective D p).1
  rw [SmoothSingular.ordinaryFunctionPeriod_pullback,SmoothSingular.ordinaryFunctionPeriod_pullback]
  exact AlgebraicTopology.singularFunctionPullback_homotopy ℂ H p (SmoothSingular.ordinaryFunctionPeriod A p x)

theorem pullback_continuouslyHomotopic
    (H : ContinuousMap.Homotopic (⟨f,hf.continuous⟩ : C(N,M)) ⟨g,hg.continuous⟩)
    (p : ℕ) : pullback A D f hf p=pullback A D g hg p := by
  obtain ⟨H⟩ := H
  apply LinearMap.ext
  exact pullback_continuousHomotopy A D f g hf hg H p

end ANNS.ManifoldDeRham
