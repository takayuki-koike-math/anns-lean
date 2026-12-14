module

public import ANNS.ChapterI.LocalFlatGaugeScalarComponents

/-! # The actual open-form equivalence induced by a local parallel frame -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.CousinData.Cocycle.LocalFlatGauge
open BundleConnection

variable {ι E M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] {c : Cocycle ι M G} {U : Opens M}
    (g : LocalFlatGauge c U) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))


variable (D : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ)
    (((NativeIdentityCanonical.cocycle M 1)).NativeFiber (F := Fin 1 → ℂ) (NativeIdentityCanonical.flat M 1))) {p : ℕ}

local instance (x : M) : NormedAddCommGroup (TangentSpace 𝓘(ℝ,E) x) :=
  inferInstanceAs (NormedAddCommGroup E)
local instance (x : M) : NormedSpace ℝ (TangentSpace 𝓘(ℝ,E) x) :=
  inferInstanceAs (NormedSpace ℝ E)

theorem toScalarComponents_apply (η : Primal.Open.Space A U p) (i : Fin r) (x : M)
    (v : Fin p → TangentSpace 𝓘(ℝ,E) x) :
    (g.toScalarComponents hc A D η i).val x v 0=g.nativeEquiv hc x (η.val x v) i := rfl

theorem toScalarComponents_fromScalarComponents (η : Fin r → Primal.Open.Space D U p) :
    g.toScalarComponents hc A D (g.fromScalarComponents hc A D η)=η := by
  funext i
  apply Subtype.ext
  funext x
  apply ContinuousAlternatingMap.ext
  intro v
  funext k
  have hk : k=0 := Subsingleton.elim _ _
  subst k
  rw [toScalarComponents_apply]
  change (g.nativeEquiv hc x) ((g.nativeEquiv hc x).symm (fun j ↦ (η j).val x v 0)) i=_
  rw [ContinuousLinearEquiv.apply_symm_apply]

theorem fromScalarComponents_toScalarComponents (η : Primal.Open.Space A U p) :
    g.fromScalarComponents hc A D (g.toScalarComponents hc A D η)=η := by
  apply Subtype.ext
  change g.nativePrimalForm hc (fun x ↦ (ScalarVectorForms.componentEquiv _ r p).symm
    (fun i ↦ NativeIdentityFlat.toScalarSection (NativeIdentityCanonical.cocycle M 1) (NativeIdentityCanonical.flat M 1) (g.toScalarComponents hc A D η i).val x))=η.val
  simp only [scalarSection_toScalarComponents]
  have he : (fun x ↦ (ScalarVectorForms.componentEquiv _ r p).symm
      (fun i ↦ g.flatScalarSection hc η.val i x))=g.flatPrimalForm hc η.val := by
    funext x
    exact (ScalarVectorForms.componentEquiv _ r p).symm_apply_apply _
  rw [he,nativePrimalForm_flatPrimalForm]

def scalarComponentsEquiv (p : ℕ) : Primal.Open.Space A U p ≃ₗ[ℂ] (Fin r → Primal.Open.Space D U p) where
  toFun := g.toScalarComponents hc A D
  invFun := g.fromScalarComponents hc A D
  left_inv := g.fromScalarComponents_toScalarComponents hc A D
  right_inv := g.toScalarComponents_fromScalarComponents hc A D
  map_add' η θ := by
    funext i
    apply Subtype.ext
    funext x
    apply ContinuousAlternatingMap.ext
    intro v
    funext k
    have hk : k=0 := Subsingleton.elim _ _
    subst k
    change (g.toScalarComponents hc A D (η+θ) i).val x v 0=
      (g.toScalarComponents hc A D η i).val x v 0+(g.toScalarComponents hc A D θ i).val x v 0
    rw [toScalarComponents_apply,toScalarComponents_apply,toScalarComponents_apply]
    change (g.nativeEquiv hc x) (η.val x v+θ.val x v) i=_
    rw [map_add]
    rfl
  map_smul' z η := by
    funext i
    apply Subtype.ext
    funext x
    apply ContinuousAlternatingMap.ext
    intro v
    funext k
    have hk : k=0 := Subsingleton.elim _ _
    subst k
    change (g.toScalarComponents hc A D (z • η) i).val x v 0=
      z • (g.toScalarComponents hc A D η i).val x v 0
    rw [toScalarComponents_apply,toScalarComponents_apply]
    change (g.nativeEquiv hc x) (z • η.val x v) i=_
    rw [map_smul]
    rfl

end ANNS.CousinData.Cocycle.LocalFlatGauge
