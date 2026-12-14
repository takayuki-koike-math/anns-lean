module

public import ANNS.ChapterI.LocalFormCurrents
public import ANNS.ChapterI.BundleFormalAdjoint
public import ANNS.ChapterI.OpenDeRhamCohomology
public import ANNS.ChapterI.CompactDeRhamComplex

/-! # Integration by parts for open-domain smooth forms and actual LF tests

Only the test form has compact support. Smoothness of the primal form is
needed only on the open domain. Compactly supported scalar wedge extension
and the proved Euclidean Stokes theorem supply the identity.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped ContDiff Distributions

namespace ANNS.OpenEuclideanForms
open ExteriorPairing ExteriorFormalAdjoint

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    [IsScalarTower ℝ ℂ F] [FiniteDimensional ℂ F] {p q : ℕ}
    (U : Opens (ExteriorFormalAdjoint.Space p q))

local instance : NormedAddCommGroup (F →L[ℂ] ℂ) := inferInstance
local instance : NormedSpace ℝ (F →L[ℂ] ℂ) := inferInstance
local instance : NormedSpace ℂ (F →L[ℂ] ℂ) := inferInstance
local instance (k : ℕ) : NormedAddCommGroup (Form (ExteriorFormalAdjoint.Space p q) F (Fin k)) := inferInstance
local instance (k : ℕ) : NormedSpace ℝ (Form (ExteriorFormalAdjoint.Space p q) F (Fin k)) := inferInstance
local instance (k : ℕ) : NormedAddCommGroup (Form (ExteriorFormalAdjoint.Space p q) (F →L[ℂ] ℂ) (Fin k)) := inferInstance
local instance (k : ℕ) : NormedSpace ℝ (Form (ExteriorFormalAdjoint.Space p q) (F →L[ℂ] ℂ) (Fin k)) := inferInstance

theorem integral_wedge_stokes (α : Space (F := F) U p)
    (β : CompactDeRham.Space (F := F →L[ℂ] ℂ) U q) :
    (∫ x,wedgeAlgebraic (d U α x) (β x) (BundleConnection.leftBasis p q))=
      (-1 : ℂ)^(p+1)*(∫ x,wedgeAlgebraic (α x) (CompactDeRham.d U q β x)
        (BundleConnection.rightBasis p q)) := by
  let ζ : ExteriorFormalAdjoint.Space p q → Form (ExteriorFormalAdjoint.Space p q) ℂ (Fin (p+q)) :=
    fun x ↦ wedgeFinRealCLM (α x) (β x)
  have hζ : ContDiffOn ℝ ∞ ζ U := by
    let L := wedgeFinRealCLM (E := ExteriorFormalAdjoint.Space p q) (F := F) (p := p) (q := q)
    change ContDiffOn ℝ ∞ (fun x ↦ L (α x) (β x)) U
    have hL : ContDiffOn ℝ ∞ (fun x ↦ L (α x)) U := L.contDiff.comp_contDiffOn (smooth U α)
    exact hL.clm_apply β.contDiff.contDiffOn
  have hsup : tsupport ζ ⊆ tsupport β := by
    apply closure_minimal _ (isClosed_tsupport _)
    intro x hx
    by_contra hn
    apply hx
    change wedgeFinRealCLM (α x) (β x)=0
    rw [image_eq_zero_of_notMem_tsupport hn,map_zero]
  have hK : HasCompactSupport ζ :=
    β.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) hsup
  have hI := BoxFormStokes.compact_stokes_on ζ U.isOpen hζ hK (fun _ hx ↦ β.tsupport_subset (hsup hx))
  have hL : Integrable (fun x ↦ wedgeAlgebraic (d U α x) (β x) (BundleConnection.leftBasis p q)) :=
    wedge_integrable _ volume U _ ((smooth U (d U α)).continuousOn.locallyIntegrableOn U.isOpen.measurableSet) β
  have hR : Integrable (fun x ↦ wedgeAlgebraic (α x) (CompactDeRham.d U q β x) (BundleConnection.rightBasis p q)) :=
    wedge_integrable _ volume U _ ((smooth U α).continuousOn.locallyIntegrableOn U.isOpen.measurableSet)
      (CompactDeRham.d U q β)
  have he (x : ExteriorFormalAdjoint.Space p q) :
      extDeriv ζ x (BoxFormStokes.frame (p+q))=
        wedgeAlgebraic (d U α x) (β x) (BundleConnection.leftBasis p q)+
        (-1 : ℂ)^p*wedgeAlgebraic (α x) (CompactDeRham.d U q β x) (BundleConnection.rightBasis p q) := by
    by_cases hx : x ∈ U
    · rw [d_apply_mem U α hx]
      change extDeriv ζ x _=wedgeAlgebraic (extDeriv (α : _ → _) x) (β x) _+
        (-1 : ℂ)^p*wedgeAlgebraic (α x) (extDeriv (β : _ → _) x) _
      rw [show extDeriv ζ x=_ from extDeriv_wedge (α : _ → _) (β : _ → _)
        (((smooth U α).contDiffAt (U.isOpen.mem_nhds hx)).differentiableAt (by simp))
        (β.contDiff.differentiable (by simp) x)]
      simp only [ContinuousAlternatingMap.add_apply,ContinuousAlternatingMap.smul_apply,
        reindex_apply,wedge_apply,zsmul_eq_mul,Int.cast_pow,Int.cast_neg,Int.cast_one]
      rw [BundleConnection.leftBasis_frame,BundleConnection.rightBasis_frame]
    · have hb : β x=0 := β.zero_on_compl hx
      have hd : CompactDeRham.d U q β x=0 := (CompactDeRham.d U q β).zero_on_compl hx
      have hn : x ∉ tsupport ζ := fun hz ↦ hx (β.tsupport_subset (hsup hz))
      rw [(notMem_tsupport_iff_eventuallyEq.mp hn).extDeriv_eq,hb,hd]
      simp only [extDeriv,fderiv_zero,Pi.zero_apply,map_zero,
        ← coefficient_eq_wedge,mul_zero,add_zero]
      exact congrArg (fun L : ExteriorFormalAdjoint.Space p q [⋀^Fin (p+q+1)]→L[ℝ] ℂ ↦
        L (BoxFormStokes.frame (p+q)))
        ((ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (ExteriorFormalAdjoint.Space p q) ℂ).map_zero)
  have hsum : (∫ x,wedgeAlgebraic (d U α x) (β x) (BundleConnection.leftBasis p q))+
      (-1 : ℂ)^p*(∫ x,wedgeAlgebraic (α x) (CompactDeRham.d U q β x)
        (BundleConnection.rightBasis p q))=0 := by
    rw [← integral_const_mul,← integral_add hL (hR.const_mul _)]
    exact (integral_congr_ae (Eventually.of_forall fun x ↦ (he x).symm)).trans hI
  rw [pow_succ,mul_neg_one,neg_mul]
  exact eq_neg_of_add_eq_zero_left hsum

end ANNS.OpenEuclideanForms
