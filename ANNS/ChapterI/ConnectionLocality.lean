module

public import ANNS.ChapterI.ConnectionGaugeCalculus

/-! # Smoothness, locality and the first-jet formula for a connection -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology
open scoped ContDiff

namespace ANNS.ConnectionForms

variable (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    (p : ℕ)

local instance instConnectionLocalityFormGroup : NormedAddCommGroup (Form E F p) := inferInstance
local instance instConnectionLocalityFormReal : NormedSpace ℝ (Form E F p) := inferInstance
local instance instConnectionLocalityFormComplex : NormedSpace ℂ (Form E F p) := inferInstance
local instance instConnectionLocalityOneGroup : NormedAddCommGroup (OneForm E F) := inferInstance
local instance instConnectionLocalityOneReal : NormedSpace ℝ (OneForm E F) := inferInstance
local instance instConnectionLocalityOneComplex : NormedSpace ℂ (OneForm E F) := inferInstance

def realAction : Form E F p →L[ℝ] OneForm E F →L[ℝ] Form E F (p+1) :=
  (ContinuousLinearMap.restrictScalarsL ℂ (OneForm E F) (Form E F (p+1)) ℝ ℝ).comp
    ((action E F p).restrictScalars ℝ)

theorem covariantExterior_smooth {U : Set E} (hU : IsOpen U)
    (A : E → OneForm E F) (η : E → Form E F p)
    (hA : ContDiffOn ℝ ∞ A U) (hη : ContDiffOn ℝ ∞ η U) :
    ContDiffOn ℝ ∞ (covariantExterior E F p A η) U :=
  (ExteriorDerivative.contDiffOn_extDeriv E F p hU hη).add
    (((realAction E F p).contDiff.comp_contDiffOn hη).clm_apply hA)

def jetOperator (A : OneForm E F) :
    ((E →L[ℝ] Form E F p) × Form E F p) →L[ℂ] Form E F (p+1) :=
  (ExteriorDerivative.alternation E F p).comp (ContinuousLinearMap.fst ℂ _ _)+
    ((action E F p).flip A).comp (ContinuousLinearMap.snd ℂ _ _)

theorem jetOperator_apply (A : OneForm E F) (D : E →L[ℝ] Form E F p) (η : Form E F p) :
    jetOperator E F p A (D,η)=ExteriorDerivative.alternation E F p D+action E F p η A := rfl

theorem covariantExterior_eq_jet (A : E → OneForm E F) (η : E → Form E F p) (x : E) :
    covariantExterior E F p A η x=jetOperator E F p (A x) (fderiv ℝ η x,η x) := rfl

theorem covariantExterior_zero (A : E → OneForm E F) :
    covariantExterior E F p A (fun _ ↦ 0)=0 := by
  funext x
  change ExteriorDerivative.alternation E F p (fderiv ℝ (fun _ : E ↦ (0 : Form E F p)) x)+
    action E F p 0 (A x)=0
  rw [(hasFDerivAt_const (0 : Form E F p) x).fderiv,map_zero,map_zero,zero_apply,add_zero]

theorem covariantExterior_zero_of_eventually (A : E → OneForm E F)
    (η : E → Form E F p) {x : E} (hη : η =ᶠ[𝓝 x] 0) :
    covariantExterior E F p A η x=0 := by
  rw [covariantExterior_eventuallyEq E F p A hη]
  exact congrFun (covariantExterior_zero E F p A) x

theorem covariantExterior_tsupport (A : E → OneForm E F) (η : E → Form E F p) :
    tsupport (covariantExterior E F p A η) ⊆ tsupport η := by
  apply closure_minimal _ isClosed_closure
  intro x hx
  by_contra hn
  have hη : η x=0 := notMem_support.mp (fun h ↦ hn (subset_tsupport η h))
  have hd : extDeriv η x=0 := notMem_support.mp
    (fun h ↦ hn (ExteriorDerivative.tsupport_extDeriv_subset E F p η (subset_tsupport _ h)))
  apply hx
  rw [covariantExterior,hd,hη,map_zero,zero_apply,add_zero]

end ANNS.ConnectionForms
