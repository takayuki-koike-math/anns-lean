module

public import ANNS.ChapterI.NativeOpenCurrentSequence
public import Mathlib.Algebra.Homology.ConcreteCategory

/-! # Native flat-current connecting classes, including the test-degree endpoint

Cycles in test degree zero are all currents. Actual representatives of
mathlib's connecting map are identified without replacing its construction.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open CategoryTheory Set Function Topology Bundle TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.NativeOpenCurrents
open BundleConnection

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
    {r : ℕ} {B : M → Type*} [∀ x,NormedAddCommGroup (B x)]
    [∀ x,NormedSpace ℝ (B x)] [∀ x,NormedSpace ℂ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)] [FiberBundle (Fin r → ℂ) B]
    [VectorBundle ℂ (Fin r → ℂ) B] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) B)
    (Γ : Atlas A) (hΓ : ParallelFrames A Γ)

local instance (p : ℕ) : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance (p : ℕ) : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance (p : ℕ) : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance (p : ℕ) : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) B (Fin p) x) := fun _ ↦ inferInstance

def cycles (U : Opens M) : (p : ℕ) → Submodule ℂ (Current A U p)
  | 0 => ⊤
  | p+1 => (d A Γ U p).ker

instance (U : Opens M) (p : ℕ) : AddCommGroup (cycles A Γ U p) := (cycles A Γ U p).addCommGroup
instance (U : Opens M) (p : ℕ) : Module ℂ (cycles A Γ U p) := (cycles A Γ U p).module

theorem cycle_next_zero (U : Opens M) (p : ℕ) (a : cycles A Γ U p) :
    (forget₂ (ModuleCat ℂ) Ab).map
      ((complex A Γ hΓ U).d p ((ComplexShape.down ℕ).next p)) a.val=0 := by
  cases p with
  | zero => simp [complex]
  | succ p =>
    rw [(ComplexShape.down ℕ).next_eq' (show (ComplexShape.down ℕ).Rel (p+1) p from rfl)]
    simp only [complex,ChainComplex.of_d]
    exact a.property

def homologyClass (U : Opens M) (p : ℕ) (a : cycles A Γ U p) : (complex A Γ hΓ U).homology p :=
  ((complex A Γ hΓ U).homologyπ p).hom ((complex A Γ hΓ U).cyclesMk a.val
    ((ComplexShape.down ℕ).next p) rfl (cycle_next_zero A Γ hΓ U p a))

variable [SigmaCompactSpace M] (U V : Opens M)

include hΓ in
theorem connecting_cycle (p : ℕ)
    (b : Current A U (p+1) × Current A V (p+1)) (z : Current A (U ⊔ V) p)
    (hz : pairRestriction A U V p z=pairD A Γ U V p b) : z ∈ cycles A Γ (U ⊔ V) p := by
  cases p with
  | zero => trivial
  | succ p =>
    change d A Γ (U ⊔ V) p z=0
    apply (BundleOpenCurrent.short_exact (A.formCover (Fin p)) U V).1
    rw [map_zero]
    change pairRestriction A U V p (d A Γ (U ⊔ V) p z)=0
    rw [← pairRestriction_d,hz]
    exact Prod.ext (d_square A Γ hΓ U p b.1) (d_square A Γ hΓ V p b.2)

theorem connecting_homologyClass (p : ℕ) (a : cycles A Γ (U ⊓ V) (p+1))
    (b : Current A U (p+1) × Current A V (p+1)) (z : cycles A Γ (U ⊔ V) p)
    (hb : difference A U V (p+1) b=a.val) (hz : pairRestriction A U V p z.val=pairD A Γ U V p b) :
    (connecting A Γ hΓ U V p).hom (homologyClass A Γ hΓ (U ⊓ V) (p+1) a)=
      homologyClass A Γ hΓ (U ⊔ V) p z := by
  have hx : (forget₂ (ModuleCat ℂ) Ab).map
      ((complex A Γ hΓ (U ⊓ V)).d (p+1) p) a.val=0 := by
    simp only [complex,ChainComplex.of_d]
    exact a.property
  have hb' : (forget₂ (ModuleCat ℂ) Ab).map
      ((shortComplex A Γ hΓ U V).g.f (p+1)) b=a.val := hb
  have hz' : (forget₂ (ModuleCat ℂ) Ab).map
      ((shortComplex A Γ hΓ U V).f.f p) z.val=
        (forget₂ (ModuleCat ℂ) Ab).map ((pairComplex A Γ hΓ U V).d (p+1) p) b := by
    simp only [pairComplex,ChainComplex.of_d]
    exact hz
  exact (shortComplex_shortExact A Γ hΓ U V).δ_apply (p+1) p rfl a.val hx b hb' z.val hz'
    ((ComplexShape.down ℕ).next p) rfl

end ANNS.NativeOpenCurrents
