module

public import ANNS.ChapterI.ExteriorTestDerivative

/-! # The actual matrix-one-form term in a connection

The construction sends a coefficient endomorphism-valued one-form `A` and a
vector-valued p-form `η` to the alternating sum `A ∧ η`. Both arguments are
complex linear and the norm estimates prove continuity.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Function

namespace ANNS.ConnectionForms

variable (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    (p : ℕ)

abbrev OneForm := E →L[ℝ] (F →L[ℂ] F)
abbrev Form := E [⋀^Fin p]→L[ℝ] F

local instance instConnectionFormActionNormedGroup : NormedAddCommGroup (Form E F p) := inferInstance
local instance instConnectionFormActionNormedComplex : NormedSpace ℂ (Form E F p) := inferInstance
local instance instConnectionFormActionOneGroup : NormedAddCommGroup (OneForm E F) := inferInstance
local instance instConnectionFormActionOneComplex : NormedSpace ℂ (OneForm E F) := inferInstance
local instance instConnectionFormActionRawGroup : NormedAddCommGroup (E →L[ℝ] Form E F p) := inferInstance
local instance instConnectionFormActionRawComplex : NormedSpace ℂ (E →L[ℝ] Form E F p) := inferInstance

def coefficientAction : (F →L[ℂ] F) →L[ℂ] Form E F p →L[ℂ] Form E F p :=
  (LinearMap.mk₂ ℂ (fun (L : F →L[ℂ] F) (η : Form E F p) ↦
      (L.restrictScalars ℝ).compContinuousAlternatingMap η)
    (by intros; ext v; rfl) (by intros; ext v; rfl)
    (by intro L η θ; ext v; exact L.map_add (η v) (θ v))
    (by intro c L η; ext v; exact L.map_smul c (η v))).mkContinuous₂ 1
    (fun L η ↦ by
      change ‖(L.restrictScalars ℝ).compContinuousAlternatingMap η‖ ≤ 1*‖L‖*‖η‖
      simpa only [one_mul,ContinuousLinearMap.norm_restrictScalars] using
        ContinuousLinearMap.norm_compContinuousAlternatingMap_le (L.restrictScalars ℝ) η)

theorem coefficientAction_apply (L : F →L[ℂ] F) (η : Form E F p) (v : Fin p → E) :
    coefficientAction E F p L η v=L (η v) := rfl

def rawAction (η : Form E F p) (A : OneForm E F) : E →L[ℝ] Form E F p :=
  ((coefficientAction E F p).flip η).restrictScalars ℝ ∘L A

theorem rawAction_apply (η : Form E F p) (A : OneForm E F) (u : E) (v : Fin p → E) :
    rawAction E F p η A u v=A u (η v) := rfl

def rawActionCLM : Form E F p →L[ℂ] OneForm E F →L[ℂ] (E →L[ℝ] Form E F p) :=
  (LinearMap.mk₂ ℂ (rawAction E F p)
    (by intro η θ A; ext u v; exact (A u).map_add (η v) (θ v))
    (by intro c η A; ext u v; exact (A u).map_smul c (η v))
    (by intros; ext u v; rfl) (by intros; ext u v; rfl)).mkContinuous₂ 1 (fun η A ↦ by
        change ‖rawAction E F p η A‖ ≤ 1*‖η‖*‖A‖
        apply ContinuousLinearMap.opNorm_le_bound (rawAction E F p η A) (by positivity)
        intro u
        change ‖(A u).restrictScalars ℝ |>.compContinuousAlternatingMap η‖ ≤ 1*‖η‖*‖A‖*‖u‖
        calc
          ‖((A u).restrictScalars ℝ).compContinuousAlternatingMap η‖ ≤ ‖A u‖*‖η‖ := by
            simpa only [ContinuousLinearMap.norm_restrictScalars] using
              ContinuousLinearMap.norm_compContinuousAlternatingMap_le ((A u).restrictScalars ℝ) η
          _≤(‖A‖*‖u‖)*‖η‖ := mul_le_mul_of_nonneg_right (A.le_opNorm u) (norm_nonneg η)
          _=1*‖η‖*‖A‖*‖u‖ := by ring)

def action : Form E F p →L[ℂ] OneForm E F →L[ℂ] Form E F (p+1) :=
  ((ExteriorDerivative.alternation E F p).postcomp (OneForm E F)).comp (rawActionCLM E F p)

theorem action_apply (η : Form E F p) (A : OneForm E F) (v : Fin (p+1) → E) :
    action E F p η A v=∑ i : Fin (p+1),((-1 : ℤ)^i.val) • A (v i) (η (i.removeNth v)) := by
  change ContinuousAlternatingMap.alternatizeUncurryFin (rawAction E F p η A) v=_
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  rfl

end ANNS.ConnectionForms
