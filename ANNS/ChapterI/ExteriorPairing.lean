module

public import Mathlib.LinearAlgebra.Alternating.DomCoprod
public import Mathlib.Analysis.Normed.Module.Alternating.Basic
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.FunProp

/-! # The actual exterior product followed by the vector/dual pairing, toward I.8.19

Forms are continuous real alternating maps, with complex vector coefficients.
The exterior product is mathlib's shuffle-normalized `AlternatingMap.domCoprod`.
Evaluation on a frame is constructed as a continuous complex bilinear map;
neither its value nor its boundedness is an external input.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Function TensorProduct

namespace ANNS.ExteriorPairing

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

abbrev Form (E F ι : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] := E [⋀^ι]→L[ℝ] F

def evaluate (v : ι → E) : Form E F ι →L[ℂ] F where
  toFun a := a v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_eval_const v

/-- The canonical tensor contraction, using the complex-linear dual. -/
def dualTensorPairing : F ⊗[ℝ] (F →L[ℂ] ℂ) →ₗ[ℝ] ℂ :=
  TensorProduct.lift (LinearMap.mk₂ ℝ (fun (a : F) (b : F →L[ℂ] ℂ) ↦ b a)
    (fun a c b ↦ b.map_add a c) (fun r a b ↦ b.map_smul_of_tower r a)
    (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl))

def wedgeAlgebraic (a : Form E F ι) (b : Form E (F →L[ℂ] ℂ) κ) :
    E [⋀^ι ⊕ κ]→ₗ[ℝ] ℂ :=
  dualTensorPairing.compAlternatingMap (a.toAlternatingMap.domCoprod b.toAlternatingMap)

/-- The coefficient of the paired exterior product on any ordered frame. -/
def coefficient (v : ι ⊕ κ → E) :
    Form E F ι →L[ℂ] Form E (F →L[ℂ] ℂ) κ →L[ℂ] ℂ :=
  ∑ σ : Equiv.Perm.ModSumCongr ι κ,Equiv.Perm.sign σ.out •
    (ContinuousLinearMap.apply ℂ ℂ).bilinearComp
      (evaluate (fun i ↦ v (σ.out (Sum.inl i))))
      (evaluate (fun j ↦ v (σ.out (Sum.inr j))))

theorem coefficient_eq_wedge (v : ι ⊕ κ → E)
    (a : Form E F ι) (b : Form E (F →L[ℂ] ℂ) κ) :
    coefficient v a b = wedgeAlgebraic a b v := by
  classical
  simp only [coefficient,sum_apply,smul_apply,
    ContinuousLinearMap.bilinearComp_apply,ContinuousLinearMap.apply_apply,evaluate]
  rw [wedgeAlgebraic,LinearMap.compAlternatingMap_apply,AlternatingMap.domCoprod_apply,sum_apply,map_sum]
  apply Finset.sum_congr rfl
  intro σ _
  have hσ : AlternatingMap.domCoprod.summand a.toAlternatingMap b.toAlternatingMap σ =
      AlternatingMap.domCoprod.summand a.toAlternatingMap b.toAlternatingMap
        (Quotient.mk'' σ.out) := congrArg _ (Quotient.out_eq σ).symm
  rw [hσ,AlternatingMap.domCoprod.summand_mk'']
  simp [dualTensorPairing]

theorem coefficient_bound (v : ι ⊕ κ → E) :
    ∃ c : ℝ,0 < c ∧ ∀ (a : Form E F ι) (b : Form E (F →L[ℂ] ℂ) κ),
      ‖wedgeAlgebraic a b v‖ ≤ c * ‖a‖ * ‖b‖ := by
  obtain ⟨c,hc,hb⟩ := (coefficient (F := F) v).isBoundedBilinearMap.bound
  refine ⟨c,hc,?_⟩
  intro a b
  rw [← coefficient_eq_wedge]
  exact hb a b

theorem coefficient_continuous (v : ι ⊕ κ → E) :
    Continuous (fun p : Form E F ι × Form E (F →L[ℂ] ℂ) κ ↦
      wedgeAlgebraic p.1 p.2 v) := by
  simp only [← coefficient_eq_wedge]
  exact (coefficient (F := F) v).continuous₂

/-- The paired exterior product is itself a continuous alternating form. -/
def wedge (a : Form E F ι) (b : Form E (F →L[ℂ] ℂ) κ) : Form E ℂ (ι ⊕ κ) where
  toAlternatingMap := wedgeAlgebraic a b
  cont := by
    change Continuous (fun v ↦ wedgeAlgebraic a b v)
    simp only [← coefficient_eq_wedge,coefficient,sum_apply,smul_apply,
      ContinuousLinearMap.bilinearComp_apply,ContinuousLinearMap.apply_apply,evaluate]
    change Continuous (fun v : ι ⊕ κ → E ↦ ∑ σ : Equiv.Perm.ModSumCongr ι κ,
      Equiv.Perm.sign σ.out • (b (fun j ↦ v (σ.out (Sum.inr j))))
        (a (fun i ↦ v (σ.out (Sum.inl i)))))
    fun_prop

theorem wedge_apply (a : Form E F ι) (b : Form E (F →L[ℂ] ℂ) κ) (v : ι ⊕ κ → E) :
    wedge a b v = wedgeAlgebraic a b v := rfl

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- Pullback commutes with the natural paired exterior product. -/
theorem wedge_pullback (L : E' →L[ℝ] E) (a : Form E F ι) (b : Form E (F →L[ℂ] ℂ) κ) :
    wedgeAlgebraic (a.compContinuousLinearMap L) (b.compContinuousLinearMap L) =
      (wedgeAlgebraic a b).compLinearMap L.toLinearMap := by
  ext v
  simp only [AlternatingMap.compLinearMap_apply,← coefficient_eq_wedge,coefficient,
    sum_apply,smul_apply,ContinuousLinearMap.bilinearComp_apply,
    ContinuousLinearMap.apply_apply,evaluate]
  rfl

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedSpace ℂ G] [IsScalarTower ℝ ℂ G]

def dualChange (A : F ≃L[ℂ] G) : (F →L[ℂ] ℂ) →L[ℂ] (G →L[ℂ] ℂ) :=
  (ContinuousLinearMap.compL ℂ G F ℂ).flip A.symm.toContinuousLinearMap

/-- Changing a bundle frame and its dual frame leaves the paired top form unchanged. -/
theorem wedge_frame_change (A : F ≃L[ℂ] G)
    (a : Form E F ι) (b : Form E (F →L[ℂ] ℂ) κ) :
    wedgeAlgebraic ((A.toContinuousLinearMap.restrictScalars ℝ).compContinuousAlternatingMap a)
      (((dualChange A).restrictScalars ℝ).compContinuousAlternatingMap b) = wedgeAlgebraic a b := by
  ext v
  simp only [← coefficient_eq_wedge,coefficient,sum_apply,smul_apply,
    ContinuousLinearMap.bilinearComp_apply,ContinuousLinearMap.apply_apply,evaluate]
  apply Finset.sum_congr rfl
  intro σ _
  change Equiv.Perm.sign σ.out •
    (b (fun j ↦ v (σ.out (Sum.inr j))))
      (A.symm (A (a (fun i ↦ v (σ.out (Sum.inl i)))))) = _
  rw [A.symm_apply_apply]
  rfl

end ANNS.ExteriorPairing
