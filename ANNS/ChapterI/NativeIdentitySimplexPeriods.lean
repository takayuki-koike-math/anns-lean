module

public import ANNS.ChapterI.NativeIdentityScalarDifferential
public import ANNS.ChapterI.SmoothSingularImageCompact

/-! # Actual simplex periods of identity-transition native rank-one forms

The functional is the existing scalar integration current under the
proved pointwise scalar identification. Its value and Stokes identity
are therefore the actual integrals, not abstract cohomology choices.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle MeasureTheory
open scoped ContDiff Manifold BigOperators

namespace ANNS.NativeIdentityFlat
open BundleConnection SmoothSingular

variable {ι E M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [Group G] [TopologicalSpace G]
    [DistribMulAction G (Fin 1 → ℂ)] [SMulCommClass G ℂ (Fin 1 → ℂ)]
    [ContinuousSMul G (Fin 1 → ℂ)] (c : CousinData.Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (c.NativeFiber (F := Fin 1 → ℂ) hc))
    (ht : ∀ i j x,x ∈ c.U i → x ∈ c.U j → c.transition i j x=1)
    (D : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ))) {p : ℕ}

local instance nativePeriodModelGroup (p : ℕ) : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance nativePeriodModelComplex (p : ℕ) : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance nativePeriodModelReal (p : ℕ) : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance nativePeriodFiberGroup (p : ℕ) : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) (Trivial M (Fin 1 → ℂ)) (Fin p) x) := fun _ ↦ inferInstance

def simplexPeriod (σ : Simplex E M p) : Primal.Forms A p →ₗ[ℂ] ℂ :=
  (current D σ).toLinearMap.comp (scalarFormsEquiv c hc A ht D p).toLinearMap

theorem simplexPeriod_apply (σ : Simplex E M p) (α : Primal.Forms A p) :
    simplexPeriod c hc A ht D σ α=∫ x in SimplexCurrents.simplex p,
      α.val ((extension σ).map x)
        (fun i ↦ mfderiv 𝓘(ℝ,Fin p → ℝ) 𝓘(ℝ,E) (extension σ).map x (Pi.single i 1)) 0 := by
  change current D σ (toScalarForm c hc A ht D α)=_
  rw [current,ManifoldSimplexCurrents.current_apply,scalarForm_toScalarForm]
  rfl

theorem simplexPeriod_congr (σ : Simplex E M p) (α β : Primal.Forms A p)
    (h : ∀ x : SimplexCurrents.simplex p,α.val (σ.val x)=β.val (σ.val x)) :
    simplexPeriod c hc A ht D σ α=simplexPeriod c hc A ht D σ β := by
  rw [simplexPeriod_apply,simplexPeriod_apply]
  apply setIntegral_congr_fun (SimplexCurrents.simplex_isCompact p).measurableSet
  intro x hx
  have he := h ⟨x,hx⟩
  rw [← extension_apply σ ⟨x,hx⟩] at he
  exact congrArg (fun η ↦ η
    (fun i ↦ mfderiv 𝓘(ℝ,Fin p → ℝ) 𝓘(ℝ,E) (extension σ).map x (Pi.single i 1)) 0) he

theorem simplexPeriod_stokes (σ : Simplex E M (p+1)) (α : Primal.Forms A p) :
    simplexPeriod c hc A ht D σ (FlatPrimalDeRham.d c hc A p α)=
      ∑ i : Fin (p+2),(-1 : ℤ)^i.val • simplexPeriod c hc A ht D (face σ i) α := by
  change current D σ (scalarFormsEquiv c hc A ht D (p+1) (FlatPrimalDeRham.d c hc A p α))=_
  rw [scalarFormsEquiv_d]
  exact stokes D σ (scalarFormsEquiv c hc A ht D p α)

end ANNS.NativeIdentityFlat
