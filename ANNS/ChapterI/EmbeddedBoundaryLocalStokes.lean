module

public import ANNS.ChapterI.EmbeddedBoundaryPieces
public import ANNS.ChapterI.RelativeHalfSpaceStokes
public import ANNS.ChapterI.ManifoldTestExterior

/-! # Stokes on a half-space slice for an ambient test form

The right side uses the pullback by the actual restricted parametrization.
The minus sign is the outward-first sign along the first coordinate face.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.EmbeddedBoundary.Patch
open BoxFormStokes ManifoldExteriorDerivative ManifoldSimplexCurrents ManifoldFormMaps

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] {n : ℕ} {Y : Set M}

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))

local instance instLocalModelAdd (p : ℕ) : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instLocalModelComplex (p : ℕ) : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instLocalModelReal (p : ℕ) : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instLocalFiberAdd (p : ℕ) : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) (Trivial M (Fin 1 → ℂ)) (Fin p) x) :=
  fun _ ↦ inferInstance

variable (P : Patch E Y n)

def face : (Fin n → ℝ) → Model n := (0 : Fin (n+1)).insertNth (α := fun _ ↦ ℝ) 0

def trace (f : SmoothForms (m := n) A) : ℂ :=
  P.sign • (-(∫ z in {z | face z ∈ P.domain},
    pullback (P.param ∘ face) (scalarForm A f) z (fun j ↦ Pi.single j 1)))

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem face_mem {z : Fin n → ℝ} (hz : face z ∈ P.domain) : face z ∈ P.slice := by
  refine ⟨hz,?_⟩
  change 0 ≤ (0 : Fin (n+1)).insertNth (α := fun _ ↦ ℝ) 0 z 0
  rw [Fin.insertNth_apply_same]

theorem trace_vanishes (f : SmoothForms (m := n) A)
    (h : ∀ z,face z ∈ P.domain → scalarForm A f (P.param (face z))=0) :
    P.trace A f=0 := by
  have hz : (∫ z in {z | face z ∈ P.domain},
      pullback (P.param ∘ face) (scalarForm A f) z (fun j ↦ Pi.single j 1))=0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem (P.open_domain.measurableSet.preimage
      (faceMap_smooth n 0 0).continuous.measurable)] with z hZ
    unfold pullback
    rw [Function.comp_apply,h z hZ]
    rfl
  rw [trace,hz,neg_zero,smul_zero]

theorem local_stokes [T2Space M] (hY : IsClosed Y) (K : Compacts M)
    (hK : (K : Set M) ⊆ P.ambient) (f : SmoothForms (m := n) A)
    (hf : f ∈ (A.formCover (Fin n)).supported K) :
    P.integral A (smoothD A f)=P.trace A f := by
  let η := scalarForm A f
  have hs : ∀ x ∈ P.slice,x ∉ P.carrier hY K hK → pullback P.param η =ᶠ[𝓝 x] 0 := by
    intro x hx h
    have hn : P.param x ∉ K := fun he ↦ h (P.mem_carrier hx he)
    filter_upwards [(P.smooth.continuousOn.continuousAt (P.open_domain.mem_nhds hx.1)).eventually
      (K.isCompact.isClosed.isOpen_compl.mem_nhds hn)] with y hy
    unfold pullback η
    rw [scalar_zero A f hf hy]
    ext v
    rfl
  unfold integral value trace
  rw [integral_smul,smoothD_scalarForm]
  apply congrArg (fun z : ℂ ↦ P.sign • z)
  calc
    _ = (∫ x in P.slice,extDeriv (pullback P.param η) x (frame n)) := by
      apply setIntegral_congr_fun P.measurable_slice
      intro x hx
      exact congrArg (fun b ↦ b (frame n)) (pullback_d A P.param η P.open_domain P.smooth
        (coordinate_smooth A f) hx.1).symm
    _ = -(∫ z in {z | face z ∈ P.domain},
        faceCoefficient n 0 (pullback P.param η (face z))) :=
      relative_halfSpace_stokes 0 _ P.open_domain (P.carrier hY K hK).isCompact
        ((P.param_subset hK).trans inter_subset_left)
        (pullback_smooth A P.param η P.open_domain P.smooth (coordinate_smooth A f)) hs
    _ = _ := by
      congr 1
      apply setIntegral_congr_fun (P.open_domain.measurableSet.preimage
        (faceMap_smooth n 0 0).continuous.measurable)
      intro z hz
      simpa only [face,η,Fin.val_zero,pow_zero,one_smul] using
        local_boundary_pullback_coefficient P.param η P.open_domain P.smooth 0 z hz

end ANNS.EmbeddedBoundary.Patch
