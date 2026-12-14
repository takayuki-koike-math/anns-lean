module

public import ANNS.ChapterI.ProperTestPullback
public import ANNS.ChapterI.ManifoldPullbackNaturality
public import ANNS.ChapterI.ManifoldTestExterior

/-! # I.8.22: the degree sign in proper pushforward and exterior differentiation

For currents of dimension p+1, source and target current degrees differ by the
ambient dimension difference. The sign is proved on the actual LF strong duals.
The equivalent parity expression (-1)^(dim source + dim target) avoids natural
number subtraction in the sign exponent.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace
open scoped Manifold ContDiff

namespace ANNS.ManifoldFormMaps
open ManifoldExteriorDerivative

variable {E M V N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace N] [ChartedSpace V N] [IsManifold 𝓘(ℝ,V) ∞ N] [T2Space N]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))
    (D : SmoothBundle.AdaptedCenters (E := V) (Fin 1 → ℂ) (Trivial N (Fin 1 → ℂ)))
    (τ : N → M) (hτ : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,E) ∞ τ) (hp : IsProperMap τ)
    (K : CompactExhaustion M) (L : CompactExhaustion N) {p : ℕ}

local instance instProperCurrentDifferential1 : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instProperCurrentDifferential2 : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instProperCurrentDifferential3 : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instProperCurrentDifferential4 : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) (Trivial M (Fin 1 → ℂ)) (Fin p) x) :=
  fun _ ↦ inferInstance
local instance instProperCurrentDifferential5 : NormedAddCommGroup (DualFormBundle.Model (E := V) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instProperCurrentDifferential6 : NormedSpace ℂ (DualFormBundle.Model (E := V) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instProperCurrentDifferential7 : NormedSpace ℝ (DualFormBundle.Model (E := V) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instProperCurrentDifferential8 : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := V) (Trivial N (Fin 1 → ℂ)) (Fin p) x) :=
  fun _ ↦ inferInstance

theorem testPullback_d (f : (A.formCover (Fin p)).TestSpace K) :
    testDCLM D L (testPullback A D τ hτ hp K L f)=
      testPullback A D τ hτ hp K L (testDCLM A K f) :=
  Subtype.ext (smoothPullback_d A D τ hτ f.val)

theorem currentPushforward_d (q r : ℕ)
    (T : StrongDual ℂ ((D.formCover (Fin (p+1))).TestSpace L)) :
    currentD A K r (currentPushforward A D τ hτ hp K L T)=
      ((-1 : ℂ)^(r+q)) • currentPushforward A D τ hτ hp K L (currentD D L q T) := by
  apply ContinuousLinearMap.ext
  intro f
  change (-1 : ℂ)^(r+1)*T (testPullback A D τ hτ hp K L (testDCLM A K f))=
    (-1 : ℂ)^(r+q)*((-1 : ℂ)^(q+1)*T (testDCLM D L (testPullback A D τ hτ hp K L f)))
  rw [testPullback_d,← mul_assoc]
  congr 1
  rw [← pow_add]
  have he : r+q+(q+1)=(r+1)+2*q := by omega
  simp only [he,pow_add,pow_mul]
  norm_num

theorem currentPushforward_d_dimensions (hM : p+1 ≤ Module.finrank ℝ E)
    (hN : p+1 ≤ Module.finrank ℝ V)
    (T : StrongDual ℂ ((D.formCover (Fin (p+1))).TestSpace L)) :
    currentD A K (Module.finrank ℝ E-(p+1)) (currentPushforward A D τ hτ hp K L T)=
      ((-1 : ℂ)^(Module.finrank ℝ E+Module.finrank ℝ V)) •
        currentPushforward A D τ hτ hp K L (currentD D L (Module.finrank ℝ V-(p+1)) T) := by
  rw [currentPushforward_d A D τ hτ hp K L
    (Module.finrank ℝ V-(p+1)) (Module.finrank ℝ E-(p+1)) T]
  have he : Module.finrank ℝ E+Module.finrank ℝ V=
      (Module.finrank ℝ E-(p+1)+(Module.finrank ℝ V-(p+1)))+2*(p+1) := by omega
  have hs : (-1 : ℂ)^(Module.finrank ℝ E+Module.finrank ℝ V)=
      (-1 : ℂ)^(Module.finrank ℝ E-(p+1)+(Module.finrank ℝ V-(p+1))) := by
    rw [he]
    simp only [pow_add,pow_mul]
    norm_num
  rw [hs]

end ANNS.ManifoldFormMaps
