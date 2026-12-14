module

public import ANNS.ChapterI.FlatPrimalScalarComponents

/-! # A genuine linear equivalence with the original scalar form components -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle
open scoped ContDiff Manifold

namespace ANNS.CousinData.Cocycle
open BundleConnection

variable {ι E M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [SimplyConnectedSpace M] [LocallyPathConnectedSpace M]
    [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (D : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ))) {p : ℕ}

local instance flatScalarEquivTangentGroup (x : M) : NormedAddCommGroup (TangentSpace 𝓘(ℝ,E) x) :=
  inferInstanceAs (NormedAddCommGroup E)
local instance flatScalarEquivTangentSpace (x : M) : NormedSpace ℝ (TangentSpace 𝓘(ℝ,E) x) :=
  inferInstanceAs (NormedSpace ℝ E)

theorem toScalarComponents_fromScalarComponents (η : Fin r → ManifoldDeRham.Space D p) :
    c.toScalarComponents hc A D (c.fromScalarComponents hc A D η)=η := by
  funext i
  apply ManifoldExteriorDerivative.scalarForm_injective D
  rw [scalarForm_toScalarComponents]
  change c.flatScalarSection hc (c.nativePrimalForm hc (fun x ↦ (ScalarVectorForms.componentEquiv _ r p).symm
    (fun j ↦ ManifoldSimplexCurrents.scalarForm D (η j) x))) i=_
  unfold flatScalarSection
  rw [flatPrimalForm_nativePrimalForm]
  funext x
  ext v
  rfl

theorem fromScalarComponents_toScalarComponents (η : Primal.Forms A p) :
    c.fromScalarComponents hc A D (c.toScalarComponents hc A D η)=η := by
  apply Subtype.ext
  change c.nativePrimalForm hc (fun x ↦ (ScalarVectorForms.componentEquiv _ r p).symm
    (fun i ↦ ManifoldSimplexCurrents.scalarForm D (c.toScalarComponents hc A D η i) x))=η.val
  simp only [scalarForm_toScalarComponents]
  have he : (fun x ↦ (ScalarVectorForms.componentEquiv _ r p).symm
      (fun i ↦ c.flatScalarSection hc η.val i x))=c.flatPrimalForm hc η.val := by
    funext x
    exact (ScalarVectorForms.componentEquiv _ r p).symm_apply_apply _
  rw [he,nativePrimalForm_flatPrimalForm]

def scalarComponentsEquiv (p : ℕ) : Primal.Forms A p ≃ₗ[ℂ] (Fin r → ManifoldDeRham.Space D p) where
  toFun := c.toScalarComponents hc A D
  invFun := c.fromScalarComponents hc A D
  left_inv := c.fromScalarComponents_toScalarComponents hc A D
  right_inv := c.toScalarComponents_fromScalarComponents hc A D
  map_add' η θ := by
    funext i
    apply ManifoldFormMaps.scalar_ext D
    intro x v
    rw [Pi.add_apply,map_add]
    change ManifoldSimplexCurrents.scalarForm D (c.toScalarComponents hc A D (η+θ) i) x v=
      ManifoldSimplexCurrents.scalarForm D (c.toScalarComponents hc A D η i) x v+
        ManifoldSimplexCurrents.scalarForm D (c.toScalarComponents hc A D θ i) x v
    rw [toScalarComponents_apply,toScalarComponents_apply,toScalarComponents_apply]
    change (c.nativeFlatEquiv hc x) (η.val x v+θ.val x v) i=_
    rw [map_add]
    rfl
  map_smul' z η := by
    funext i
    apply ManifoldFormMaps.scalar_ext D
    intro x v
    rw [Pi.smul_apply,RingHom.id_apply,map_smul]
    change ManifoldSimplexCurrents.scalarForm D (c.toScalarComponents hc A D (z • η) i) x v=
      z • ManifoldSimplexCurrents.scalarForm D (c.toScalarComponents hc A D η i) x v
    rw [toScalarComponents_apply,toScalarComponents_apply]
    change (c.nativeFlatEquiv hc x) (z • η.val x v) i=_
    rw [map_smul]
    rfl

end ANNS.CousinData.Cocycle
