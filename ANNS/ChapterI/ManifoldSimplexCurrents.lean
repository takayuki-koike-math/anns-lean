module

public import ANNS.ChapterI.CompactManifoldFormCurrents
public import ANNS.ChapterI.ScalarLineForms
public import ANNS.ChapterI.SimplexCurrents
public import ANNS.ChapterI.SmoothBundleTopology

/-! # I.8.20: smooth simplices with general manifold targets

The scalar test forms are realized by the actual dual-form bundle of the
trivial complex line, with the continuous complex linear identification to
ordinary scalar-valued tangent forms proved in `ScalarLineForms`.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
open Set Function Bundle Topology TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.ManifoldSimplexCurrents
open SmoothBundle

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

structure NearSimplex (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] (m : ℕ) where
  map : (Fin m → ℝ) → M
  neighborhood : Set (Fin m → ℝ)
  isOpen : IsOpen neighborhood
  contains : SimplexCurrents.simplex m ⊆ neighborhood
  smooth : ContMDiffOn 𝓘(ℝ,Fin m → ℝ) 𝓘(ℝ,E) ∞ map neighborhood

variable (A : AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ))) {m : ℕ}

local instance instManifoldSimplexCurrentsLocal1 : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin m)) := inferInstance
local instance instManifoldSimplexCurrentsLocal2 : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin m)) := inferInstance
local instance instManifoldSimplexCurrentsLocal3 : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin m)) := inferInstance
local instance instManifoldSimplexCurrentsLocal4 : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) (Trivial M (Fin 1 → ℂ)) (Fin m) x) :=
  fun _ ↦ inferInstance

abbrev SmoothForms := (A.formCover (Fin m)).compatible

def scalarForm (f : SmoothForms (m := m) A) (x : M) : TangentSpace 𝓘(ℝ,E) x [⋀^Fin m]→L[ℝ] ℂ :=
  ScalarLineForms.scalarFormEquiv _ _ ((A.formCover (Fin m)).glue f x)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem unitSection_continuous (σ : NearSimplex E M m) :
    ContinuousOn (fun x ↦ (⟨σ.map x,fun _ ↦ (1 : ℂ)⟩ :
      TotalSpace (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))) σ.neighborhood :=
  (Trivial.homeomorphProd M (Fin 1 → ℂ)).symm.continuous.comp_continuousOn
    (σ.smooth.continuousOn.prodMk continuousOn_const)

def current (σ : NearSimplex E M m) : StrongDual ℂ (SmoothForms (m := m) A) :=
  A.compactManifoldCurrent σ.map (Pi.basisFun ℝ (Fin m)) (fun _ _ ↦ 1)
    σ.isOpen σ.smooth (unitSection_continuous σ) (SimplexCurrents.domain m) σ.contains volume

theorem current_apply (σ : NearSimplex E M m) (f : SmoothForms (m := m) A) :
    current A σ f=∫ x in SimplexCurrents.simplex m,
      scalarForm A f (σ.map x) (fun i ↦ mfderiv 𝓘(ℝ,Fin m → ℝ) 𝓘(ℝ,E) σ.map x (Pi.single i 1)) := by
  rw [current,AdaptedCenters.compactManifoldCurrent_apply]
  simp only [Pi.basisFun_apply]
  rfl

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem image_compact (σ : NearSimplex E M m) : IsCompact (σ.map '' SimplexCurrents.simplex m) :=
  (SimplexCurrents.simplex_isCompact m).image_of_continuousOn
    (σ.smooth.continuousOn.mono σ.contains)

theorem current_vanishes_off_image (σ : NearSimplex E M m) (f : SmoothForms (m := m) A)
    (hf : ∀ y ∈ σ.map '' SimplexCurrents.simplex m,scalarForm A f y=0) : current A σ f=0 := by
  rw [current_apply]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem (SimplexCurrents.simplex_isCompact m).measurableSet] with x hx
  rw [hf _ (mem_image_of_mem σ.map hx)]
  rfl

def chainCurrent : (NearSimplex E M m →₀ ℂ) →ₗ[ℂ] StrongDual ℂ (SmoothForms (m := m) A) :=
  Finsupp.linearCombination ℂ (current A)

theorem chainCurrent_single (σ : NearSimplex E M m) (z : ℂ) :
    chainCurrent A (Finsupp.single σ z)=z • current A σ := by simp [chainCurrent]

theorem current_change_cover
    (D : AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))
    (σ : NearSimplex E M m) (f : SmoothForms (m := m) A) :
    current A σ f=current D σ ((A.formCover (Fin m)).changeCover (D.formCover (Fin m)) f) := by
  rw [current_apply,current_apply]
  apply setIntegral_congr_fun (SimplexCurrents.simplex_isCompact m).measurableSet
  intro x _
  unfold scalarForm
  rw [(A.formCover (Fin m)).changeCover_preserves_section (D.formCover (Fin m)) f]

end ANNS.ManifoldSimplexCurrents
