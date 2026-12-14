module

public import ANNS.ChapterI.FlatPrimalCohomology
public import ANNS.ChapterI.ExteriorPairingZero
public import ANNS.ChapterI.FlatSectionPairing

/-! # Closed primal zero-forms are the actual parallel sections

This identifies the quotient generator with a genuine native section and
the exterior-product pairing with fiberwise evaluation on that section.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Bundle
open scoped Manifold ContDiff

namespace ANNS.CousinData.Cocycle
open ChartScalarReconstruction BundleConnection.Primal

variable {ι E M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [SimplyConnectedSpace M] [LocallyPathConnectedSpace M] [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (a : OpenPartialHomeomorph M E) (ha : a ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M)
    (hs : a.source=univ)

def flatPrimalConstant (v : Fin r → ℂ) : Forms A 0 :=
  (c.flatPrimalOpenEquiv hc A a ha hs).symm (OpenEuclideanForms.constantForm (targetOpen a) v)

theorem flatPrimalConstant_apply (v : Fin r → ℂ) (x : M)
    (w : Fin 0 → TangentSpace 𝓘(ℝ,E) x) :
    (c.flatPrimalConstant hc A a ha hs v).val x w=c.nativeFlatSection (E := E) hc v x := by
  change (c.nativeFlatEquiv hc x).symm
    (OpenEuclideanForms.constantForm (targetOpen a) v (a x)
      (fun i ↦ mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) a x (w i)))=_
  rw [OpenEuclideanForms.constantForm,OpenEuclideanForms.pack_apply_mem _ _ _
    (a.map_source (hs ▸ mem_univ x))]
  rfl

theorem flatPrimalConstant_closed (v : Fin r → ℂ) :
    FlatPrimalDeRham.d c hc A 0 (c.flatPrimalConstant hc A a ha hs v)=0 := by
  apply (c.flatPrimalOpenEquiv hc A a ha hs).injective
  change c.flatPrimalOpenEquiv hc A a ha hs
    (smoothD A (c.nativePrimalConnection hc A) _)=_
  rw [c.flatPrimalOpenEquiv_d,map_zero]
  change OpenEuclideanForms.d (targetOpen a)
    (c.flatPrimalOpenEquiv hc A a ha hs ((c.flatPrimalOpenEquiv hc A a ha hs).symm _))=0
  rw [LinearEquiv.apply_symm_apply,OpenEuclideanForms.d_constantForm]

def flatPrimalConstantCycle (v : Fin r → ℂ) : FlatPrimalDeRham.cycles c hc A 0 :=
  ⟨_,c.flatPrimalConstant_closed hc A a ha hs v⟩

theorem flatPrimalZeroEquiv_constant (hconn : IsPreconnected a.target) (b : E) (hb : b ∈ a.target)
    (v : Fin r → ℂ) :
    c.flatPrimalZeroEquiv hc A a ha hs hconn b hb
      (FlatPrimalDeRham.classOf c hc A 0 (c.flatPrimalConstantCycle hc A a ha hs v))=v := by
  change c.flatPrimalOpenEquiv hc A a ha hs
    ((c.flatPrimalOpenEquiv hc A a ha hs).symm (OpenEuclideanForms.constantForm (targetOpen a) v))
      b (fun i : Fin 0 ↦ i.elim0)=v
  rw [LinearEquiv.apply_symm_apply,OpenEuclideanForms.constantForm,
    OpenEuclideanForms.pack_apply_mem _ _ _ hb]
  rfl

theorem flatPrimal_closed_zero_constant (hconn : IsPreconnected a.target) (b : E) (hb : b ∈ a.target)
    (η : FlatPrimalDeRham.cycles c hc A 0) :
    c.flatPrimalConstantCycle hc A a ha hs
      (c.flatPrimalZeroEquiv hc A a ha hs hconn b hb (FlatPrimalDeRham.classOf c hc A 0 η))=η := by
  apply (FlatPrimalDeRham.zeroEquiv c hc A).symm.injective
  apply (c.flatPrimalZeroEquiv hc A a ha hs hconn b hb).injective
  exact c.flatPrimalZeroEquiv_constant hc A a ha hs hconn b hb _

local instance (x : M) : NormedAddCommGroup (TangentSpace 𝓘(ℝ,E) x) := inferInstanceAs (NormedAddCommGroup E)
local instance (x : M) : NormedSpace ℝ (TangentSpace 𝓘(ℝ,E) x) := inferInstanceAs (NormedSpace ℝ E)
local instance (x : M) : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ,E) x) := inferInstanceAs (FiniteDimensional ℝ E)
local instance (x : M) : FiniteDimensional ℂ (c.NativeFiber (F := Fin r → ℂ) hc x) :=
  inferInstanceAs (FiniteDimensional ℂ (Fin r → ℂ))

theorem flatPrimalConstant_wedge {p : ℕ} (v : Fin r → ℂ)
    (β : BundleConnection.Section (E := E) (B := c.NativeFiber (F := Fin r → ℂ) hc) p)
    (x : M) (w : Fin 0 ⊕ Fin p → TangentSpace 𝓘(ℝ,E) x) :
    ExteriorPairing.wedgeAlgebraic ((c.flatPrimalConstant hc A a ha hs v).val x) (β x) w=
      β x (w ∘ Sum.inr) (c.nativeFlatSection (E := E) hc v x) := by
  have he : (c.flatPrimalConstant hc A a ha hs v).val x=
      ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace 𝓘(ℝ,E) x) (Fin 0)
        (c.nativeFlatSection (E := E) hc v x) := by
    apply ContinuousAlternatingMap.ext
    exact c.flatPrimalConstant_apply hc A a ha hs v x
  rw [he]
  exact ExteriorPairing.wedge_zero_const_apply _ _ _

end ANNS.CousinData.Cocycle
