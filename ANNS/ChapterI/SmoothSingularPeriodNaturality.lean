module

public import ANNS.ChapterI.SmoothSingularMap
public import ANNS.ChapterI.SmoothSingularPeriodCochain
public import ANNS.ChapterI.ManifoldCohomologyPullback

/-! # Actual integration periods commute with native tangent pullback

The equality is proved under the integral using the manifold chain rule.
It is then descended to the original quotient cohomology.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Bundle Set MeasureTheory TopologicalSpace
open scoped ContDiff Manifold Simplicial

namespace ANNS.SmoothSingular

universe u v w
variable {E : Type v} {V : Type w} {M N : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [TopologicalSpace N] [ChartedSpace V N] [IsManifold 𝓘(ℝ,V) ∞ N]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))
    (D : SmoothBundle.AdaptedCenters (E := V) (Fin 1 → ℂ) (Trivial N (Fin 1 → ℂ)))
    (f : N → M) (hf : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,E) ∞ f)

theorem near_current_pullback (p : ℕ) (σ : ManifoldSimplexCurrents.NearSimplex V N p)
    (α : ManifoldDeRham.Space A p) :
    ManifoldSimplexCurrents.current A
      (postcomposeExtension (⊤ : Opens N) f hf.contMDiffOn σ (fun _ ↦ Set.mem_univ _)) α=
      ManifoldSimplexCurrents.current D σ (ManifoldFormMaps.smoothPullback A D f hf α) := by
  rw [ManifoldSimplexCurrents.current_apply,ManifoldSimplexCurrents.current_apply,
    ManifoldFormMaps.smoothPullback_scalarForm]
  apply setIntegral_congr_fun (SimplexCurrents.simplex_isCompact p).measurableSet
  intro x hx
  have hs := (σ.smooth x (σ.contains hx)).contMDiffAt (σ.isOpen.mem_nhds (σ.contains hx))
  have he := mfderiv_comp x (hf.mdifferentiable (by simp) _) (hs.mdifferentiableAt (by simp))
  change ManifoldSimplexCurrents.scalarForm A α (f (σ.map x))
      (fun i ↦ mfderiv 𝓘(ℝ,Fin p → ℝ) 𝓘(ℝ,E) (f ∘ σ.map) x (Pi.single i 1))=_
  rw [he]
  rfl

theorem current_postcompose (p : ℕ) (σ : Simplex V N p) (α : ManifoldDeRham.Space A p) :
    current A (postcompose f hf σ) α=current D σ (ManifoldFormMaps.smoothPullback A D f hf α) := by
  have he : postcompose f hf σ=ofNear
      (postcomposeExtension (⊤ : Opens N) f hf.contMDiffOn (extension σ) (fun _ ↦ Set.mem_univ _)) := by
    apply Subtype.ext
    funext x
    change f (σ.val x)=f ((extension σ).map x)
    rw [extension_apply]
  rw [he,current_ofNear]
  exact near_current_pullback A D f hf p (extension σ) α

theorem periodCochain_pullback (p : ℕ) (α : ManifoldDeRham.Space A p) :
    periodCochain D p (ManifoldFormMaps.smoothPullback A D f hf α)=
      SimplicialCochains.pullback ℂ (simplicialMap f hf) p (periodCochain A p α) := by
  funext s
  obtain ⟨σ,rfl⟩ := (simplexEquiv p).surjective s
  change periodCochain D p (ManifoldFormMaps.smoothPullback A D f hf α) (toSimplicial σ)=
    periodCochain A p α ((simplicialMap f hf).app _ (toSimplicial σ))
  rw [simplicialMap_simplex,periodCochain_apply,periodCochain_apply]
  exact (current_postcompose A D f hf p σ α).symm

theorem periodCohomology_pullback (p : ℕ) (x : ManifoldDeRham.Cohomology A p) :
    periodCohomology D p (ManifoldDeRham.pullback A D f hf p x)=
      SimplicialCochains.cohomologyPullback ℂ (simplicialMap f hf) p (periodCohomology A p x) := by
  refine Quotient.inductionOn x ?_
  intro α
  apply congrArg (NonnegativeCohomology.classOf (SimplicialCochains.differential (simplicial V N) ℂ)
    (SimplicialCochains.differential_square (simplicial V N) ℂ) p)
  apply Subtype.ext
  exact periodCochain_pullback A D f hf p α.val

end ANNS.SmoothSingular
