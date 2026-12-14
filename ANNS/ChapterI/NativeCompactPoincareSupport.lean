module

public import ANNS.ChapterI.NativeCompactPoincare
public import ANNS.ChapterI.NativeCompactSupportDual

/-! # The compact-base integral pairing with actual compact-support cohomology

The target is the original LF compact-support complex of dual-valued forms.
On closed representatives the pairing is precisely the intrinsic regular
current evaluated on the original compactly supported test form.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Bundle TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.NativeFixedIntegration
open BundleConnection

variable {ι M G : Type*} {n : ℕ} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M] [T2Space M] [SigmaCompactSpace M]
    [CompactSpace M] [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : CousinData.Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := Fin n → ℝ)
      (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (O : OrientedAtlasIntegral.OrientedCover A.chart) (K : CompactExhaustion M)

local instance compactPoincareSupportModelGroup (p : ℕ) : NormedAddCommGroup
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin p)) := inferInstance
local instance compactPoincareSupportModelComplex (p : ℕ) : NormedSpace ℂ
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin p)) := inferInstance
local instance compactPoincareSupportModelReal (p : ℕ) : NormedSpace ℝ
    (DualFormBundle.Model (E := Fin n → ℝ) (Fin r → ℂ) (Fin p)) := inferInstance
local instance compactPoincareSupportFiberGroup (p : ℕ) : ∀ x,AddCommGroup
    (DualFormBundle.Fiber (E := Fin n → ℝ) (c.NativeFiber (F := Fin r → ℂ) hc) (Fin p) x) := fun _ ↦ inferInstance
local instance compactPoincareSupportTestGroup : ∀ p,AddCommGroup (OpenTests A ⊤ p) := fun _ ↦ inferInstance
local instance compactPoincareSupportTestModule : ∀ p,Module ℂ (OpenTests A ⊤ p) := fun _ ↦ inferInstance

def compactSupportPoincareEquivOfFinite (p q : ℕ) (h : p+q=n)
    [FiniteDimensional ℂ (c.nativeDeRham hc A q)]
    [FiniteDimensional ℂ (c.nativeDeRham hc A (q+1))] :
    FlatPrimalDeRham.Cohomology c hc A p ≃ₗ[ℂ]
      Module.Dual ℂ (c.nativeCompactSupportDeRham hc A q) :=
  (compactPoincareEquivOfFinite c hc A O K p q h).trans
    (LinearEquiv.arrowCongr (c.nativeCompactSupportDeRhamEquiv hc A q).symm (LinearEquiv.refl ℂ ℂ))

theorem compactSupportPoincareEquivOfFinite_integral (p q : ℕ) (h : p+q=n)
    [FiniteDimensional ℂ (c.nativeDeRham hc A q)]
    [FiniteDimensional ℂ (c.nativeDeRham hc A (q+1))]
    (α : FlatPrimalDeRham.cycles c hc A p)
    (η : NonnegativeCohomology.cycles (NativeOpenCompact.d A (c.nativeConnection hc A) ⊤) q) :
    compactSupportPoincareEquivOfFinite c hc A O K p q h (FlatPrimalDeRham.classOf c hc A p α)
      (c.nativeCompactSupportClassOf hc A q η)=
        NativeRegularCurrent.regularLM A (orderedBasis n p q h) MeasureTheory.volume O K α.val
          ((A.formCover (Fin q)).openTopEquiv K η.val) := by
  change compactPoincareEquivOfFinite c hc A O K p q h (FlatPrimalDeRham.classOf c hc A p α)
    (c.nativeCompactSupportDeRhamEquiv hc A q (c.nativeCompactSupportClassOf hc A q η))=_
  rw [c.nativeCompactSupportDeRhamEquiv_classOf,compactPoincareEquivOfFinite_integral]
  congr 1

def compactSupportPoincareEquivTriangulation {κ : Type*} (T : SimplicialStars.Triangulation M κ)
    (p q : ℕ) (h : p+q=n) :
    FlatPrimalDeRham.Cohomology c hc A p ≃ₗ[ℂ]
      Module.Dual ℂ (c.nativeCompactSupportDeRham hc A q) := by
  let := c.nativeDeRham_finite_triangulation hc A T q
  let := c.nativeDeRham_finite_triangulation hc A T (q+1)
  exact compactSupportPoincareEquivOfFinite c hc A O K p q h

theorem compactSupportPoincareEquivTriangulation_integral {κ : Type*}
    (T : SimplicialStars.Triangulation M κ) (p q : ℕ) (h : p+q=n)
    (α : FlatPrimalDeRham.cycles c hc A p)
    (η : NonnegativeCohomology.cycles (NativeOpenCompact.d A (c.nativeConnection hc A) ⊤) q) :
    compactSupportPoincareEquivTriangulation c hc A O K T p q h (FlatPrimalDeRham.classOf c hc A p α)
      (c.nativeCompactSupportClassOf hc A q η)=
        NativeRegularCurrent.regularLM A (orderedBasis n p q h) MeasureTheory.volume O K α.val
          ((A.formCover (Fin q)).openTopEquiv K η.val) := by
  let := c.nativeDeRham_finite_triangulation hc A T q
  let := c.nativeDeRham_finite_triangulation hc A T (q+1)
  exact compactSupportPoincareEquivOfFinite_integral c hc A O K p q h α η

include O K in
theorem compactSupportPoincare_finrank {κ : Type*} (T : SimplicialStars.Triangulation M κ)
    (p q : ℕ) (h : p+q=n) :
    Module.finrank ℂ (FlatPrimalDeRham.Cohomology c hc A p)=
      Module.finrank ℂ (c.nativeCompactSupportDeRham hc A q) := by
  let := c.nativeDeRham_finite_triangulation hc A T q
  let := c.nativeCompactSupportDeRham_finite hc A q
  rw [(compactSupportPoincareEquivTriangulation c hc A O K T p q h).finrank_eq]
  exact Subspace.dual_finrank_eq

end ANNS.NativeFixedIntegration
