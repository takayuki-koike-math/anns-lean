module

public import ANNS.ChapterI.NativeOpenCompactSequence
public import ANNS.ChapterI.NonnegativeCohomologyRepresentatives

/-! # ANNS II.3.73–74. The original I.8 test-form sequence on representatives. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.TestMV

open Bundle TopologicalSpace BundleConnection NativeOpenCompact
open scoped ContDiff Manifold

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


local instance (U : Opens M) : ∀ p,AddCommGroup (OpenTests A U p) := fun _ ↦ inferInstance
local instance (U : Opens M) : ∀ p,Module ℂ (OpenTests A U p) := fun _ ↦ inferInstance

variable [SigmaCompactSpace M] (U V : Opens M)

abbrev cycles (U : Opens M) (p : ℕ) := NonnegativeCohomology.cycles (d A Γ U) p
abbrev cl (U : Opens M) (p : ℕ) := NonnegativeCohomology.classOf _ (d_square A Γ hΓ U) p

def boundary (p : ℕ) :
    Cohomology A Γ hΓ (U ⊔ V) p →ₗ[ℂ] Cohomology A Γ hΓ (U ⊓ V) (p+1) :=
  (homologyEquiv A Γ hΓ (U ⊓ V) (p+1)).toLinearMap.comp
    ((connecting A Γ hΓ U V p).hom.comp (homologyEquiv A Γ hΓ (U ⊔ V) p).symm.toLinearMap)

theorem boundary_class (p : ℕ) (a : cycles A Γ (U ⊔ V) p)
    (b : OpenTests A U p × OpenTests A V p) (z : cycles A Γ (U ⊓ V) (p+1))
    (hb : sum A U V p b = a.val) (hz : diagonal A U V (p+1) z.val = pairD A Γ U V p b) :
    boundary A Γ hΓ U V p (cl A Γ hΓ (U ⊔ V) p a) =
      cl A Γ hΓ (U ⊓ V) (p+1) z := by
  have hx : (forget₂ (ModuleCat ℂ) Ab).map
      ((complex A Γ hΓ (U ⊔ V)).d p (p+1)) a.val = 0 := by
    simp only [complex,NonnegativeCohomology.complex,CochainComplex.of_d]
    exact a.property
  have hb' : (forget₂ (ModuleCat ℂ) Ab).map
      ((shortComplex A Γ hΓ U V).g.f p) b = a.val := hb
  have hz' : (forget₂ (ModuleCat ℂ) Ab).map
      ((shortComplex A Γ hΓ U V).f.f (p+1)) z.val =
        (forget₂ (ModuleCat ℂ) Ab).map ((pairComplex A Γ hΓ U V).d p (p+1)) b := by
    simp only [pairComplex,CochainComplex.of_d]
    exact hz
  have eq : (connecting A Γ hΓ U V p).hom
      (NonnegativeCohomology.homologyClass _ (d_square A Γ hΓ (U ⊔ V)) p a) =
        NonnegativeCohomology.homologyClass _ (d_square A Γ hΓ (U ⊓ V)) (p+1) z :=
    (shortComplex_shortExact A Γ hΓ U V).δ_apply p (p+1) rfl a.val hx b hb' z.val hz'
      (p+2) ((ComplexShape.up ℕ).next_eq' rfl)
  have h₁ : (homologyEquiv A Γ hΓ (U ⊔ V) p).symm (cl A Γ hΓ (U ⊔ V) p a) =
      NonnegativeCohomology.homologyClass _ (d_square A Γ hΓ (U ⊔ V)) p a :=
    (LinearEquiv.symm_apply_eq _).mpr
      (NonnegativeCohomology.homologyEquiv_homologyClass _ _ _ a).symm
  exact (congrArg (homologyEquiv A Γ hΓ (U ⊓ V) (p+1))
    ((congrArg (connecting A Γ hΓ U V p).hom h₁).trans eq)).trans
      (NonnegativeCohomology.homologyEquiv_homologyClass _ _ _ z)

theorem boundary_rep (p : ℕ) (a : cycles A Γ (U ⊔ V) p) :
    ∃ (u : OpenTests A U p) (v : OpenTests A V p) (z : cycles A Γ (U ⊓ V) (p+1)),
      u.val - v.val = a.val.val ∧
      z.val.val = (d A Γ U p u).val ∧ z.val.val = (d A Γ V p v).val ∧
      boundary A Γ hΓ U V p (cl A Γ hΓ (U ⊔ V) p a) =
        cl A Γ hΓ (U ⊓ V) (p+1) z := by
  let P := ManifoldOpenPartitions.partition (E := E) U V
  let C := fun i ↦ A.formCover (Fin i)
  let b := BundleOpenSplitting.split (C p) U V P a.val
  have hb : sum A U V p b = a.val := BundleOpenSplitting.sum_split (C p) U V P a.val
  have hs : sum A U V (p+1) (pairD A Γ U V p b) = 0 := by
    rw [sum_d,hb]
    exact a.property
  let z := BundleOpenSplitting.retract (C (p+1)) U V P (pairD A Γ U V p b)
  have hz : diagonal A U V (p+1) z = pairD A Γ U V p b := by
    have e := BundleOpenSplitting.decomposition (C (p+1)) U V P (pairD A Γ U V p b)
    change diagonal A U V (p+1) z + BundleOpenSplitting.split (C (p+1)) U V P
      (sum A U V (p+1) (pairD A Γ U V p b)) = _ at e
    rwa [hs,map_zero,add_zero] at e
  have hd : d A Γ (U ⊓ V) (p+1) z = 0 := by
    apply (show Function.LeftInverse (BundleOpenSplitting.retract (C (p+2)) U V P)
      (diagonal A U V (p+2)) from BundleOpenSplitting.retract_antiDiagonal _ _ _ _).injective
    rw [map_zero,diagonal_d,hz]
    exact Prod.ext (d_square A Γ hΓ U p b.1) (d_square A Γ hΓ V p b.2)
  refine ⟨b.1,-b.2,⟨z,hd⟩,?_,?_,?_,boundary_class A Γ hΓ U V p a b _ hb hz⟩
  · change b.1.val - -b.2.val = _
    rw [sub_neg_eq_add]
    exact congrArg Subtype.val hb
  · exact congrArg (fun w : OpenTests A U (p+1) × OpenTests A V (p+1) ↦ w.1.val) hz
  · have e : -z.val = (d A Γ V p b.2).val :=
      congrArg (fun w : OpenTests A U (p+1) × OpenTests A V (p+1) ↦ w.2.val) hz
    change z.val = (d A Γ V p (-b.2)).val
    rw [map_neg]
    exact neg_eq_iff_eq_neg.mp e

end ANNS.ChapterII.LocalDeRham.TestMV
