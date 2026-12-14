module

public import ANNS.ChapterI.NativeCompactPairCohomology
public import ANNS.ChapterI.ExactFiniteDimensional
public import ANNS.ChapterI.FiniteCoverInduction

/-! # Finite-dimensional compact-support cohomology under finite union

The original compact-support Mayer-Vietoris connecting map gives the induction
step, including degree zero. No compactness of the ambient manifold is assumed.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open CategoryTheory Set Bundle TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.NativeOpenCompact
open BundleConnection

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
    {r : ℕ} {B : M → Type*} [∀ x, NormedAddCommGroup (B x)]
    [∀ x, NormedSpace ℝ (B x)] [∀ x, NormedSpace ℂ (B x)] [∀ x, IsScalarTower ℝ ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)] [FiberBundle (Fin r → ℂ) B]
    [VectorBundle ℂ (Fin r → ℂ) B] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) B)
    (Γ : Atlas A) (hΓ : ParallelFrames A Γ)

local instance compactFiniteDimensionModelGroup (p : ℕ) : NormedAddCommGroup
    (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance compactFiniteDimensionModelComplex (p : ℕ) : NormedSpace ℂ
    (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance compactFiniteDimensionModelReal (p : ℕ) : NormedSpace ℝ
    (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance compactFiniteDimensionFiberGroup (p : ℕ) : ∀ x, AddCommGroup
    (DualFormBundle.Fiber (E := E) B (Fin p) x) := fun _ => inferInstance
local instance compactFiniteDimensionTestsGroup (U : Opens M) : ∀ p, AddCommGroup (OpenTests A U p) :=
  fun _ => inferInstance
local instance compactFiniteDimensionTestsModule (U : Opens M) : ∀ p, Module ℂ (OpenTests A U p) :=
  fun _ => inferInstance

def FiniteOn (U : Opens M) : Prop := ∀ p, FiniteDimensional ℂ (Cohomology A Γ hΓ U p)

theorem finiteOn_bot : FiniteOn A Γ hΓ ⊥ := by
  intro p
  let : Subsingleton (OpenTests A ⊥ p) := ⟨fun f g => (A.formCover (Fin p)).openTest_ext ⊥ (fun x =>
    ((A.formCover (Fin p)).openTest_zero_outside ⊥ f (by simp)).trans
      ((A.formCover (Fin p)).openTest_zero_outside ⊥ g (by simp)).symm)⟩
  let : Subsingleton (Cohomology A Γ hΓ ⊥ p) := inferInstance
  infer_instance

variable [SigmaCompactSpace M]

theorem finiteOn_union (U V : Opens M) (hU : FiniteOn A Γ hΓ U)
    (hV : FiniteOn A Γ hΓ V) (hW : FiniteOn A Γ hΓ (U ⊓ V)) :
    FiniteOn A Γ hΓ (U ⊔ V) := by
  intro p
  let := hU p
  let := hV p
  let := hW (p+1)
  let := (pairCohomologyEquiv A Γ hΓ U V p).symm.finiteDimensional
  let := (homologyEquiv A Γ hΓ (U ⊓ V) (p+1)).symm.finiteDimensional
  let : FiniteDimensional ℂ ((complex A Γ hΓ (U ⊔ V)).homology p) :=
    ExactFiniteDimensional.of_exact (sumCohomology A Γ hΓ U V p).hom
      (connecting A Γ hΓ U V p).hom (exact_at_union A Γ hΓ U V p).moduleCat_range_eq_ker
  exact (homologyEquiv A Γ hΓ (U ⊔ V) p).finiteDimensional

theorem finiteOn_finset {κ : Type*} (s : Finset κ) (U : κ → Opens M)
    (hgood : ∀ t : Finset κ, t.Nonempty → t ⊆ s → FiniteOn A Γ hΓ (t.inf U)) :
    FiniteOn A Γ hΓ (s.sup U) :=
  FiniteCoverInduction.finite_union (FiniteOn A Γ hΓ) (finiteOn_bot A Γ hΓ)
    (finiteOn_union A Γ hΓ) s U hgood

end ANNS.NativeOpenCompact
