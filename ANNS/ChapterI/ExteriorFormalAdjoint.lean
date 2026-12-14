module

public import ANNS.ChapterI.CovariantExteriorLeibniz
public import ANNS.ChapterI.HalfSpaceStokes

/-! # Arbitrary-degree exterior integration by parts, including a boundary term

On the full coordinate space the test form alone has compact support. The
connection and its negative-transpose dual are the actual operators d+A∧.
On a half-space the same proof retains the outward-oriented boundary integral.
Global bundle-atlas assembly is separate from this coordinate theorem.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Equiv MeasureTheory
open scoped ContDiff

namespace ANNS.ExteriorPairing

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

local instance : NormedAddCommGroup (F →L[ℂ] ℂ) := inferInstance
local instance : NormedSpace ℝ (F →L[ℂ] ℂ) := inferInstance
local instance : NormedSpace ℂ (F →L[ℂ] ℂ) := inferInstance
local instance {η : Type*} [Fintype η] : NormedAddCommGroup (Form E F η) := inferInstance
local instance {η : Type*} [Fintype η] : NormedSpace ℝ (Form E F η) := inferInstance
local instance {η : Type*} [Fintype η] : NormedAddCommGroup (Form E (F →L[ℂ] ℂ) η) := inferInstance
local instance {η : Type*} [Fintype η] : NormedSpace ℝ (Form E (F →L[ℂ] ℂ) η) := inferInstance
local instance {η : Type*} [Fintype η] : NormedSpace ℂ (Form E (F →L[ℂ] ℂ) η) := inferInstance

theorem coefficient_hasCompactSupport (v : ι ⊕ κ → E)
    (α : E → Form E F ι) (β : E → Form E (F →L[ℂ] ℂ) κ) (hβ : HasCompactSupport β) :
    HasCompactSupport (fun x ↦ coefficient v (α x) (β x)) := by
  apply hβ.mono
  intro x hx hzero
  apply hx
  change coefficient v (α x) (β x)=0
  rw [hzero]
  exact (coefficient v (α x)).map_zero

variable [FiniteDimensional ℝ E] [FiniteDimensional ℂ F] {p q : ℕ}

theorem wedgeFin_hasCompactSupport (α : E → Form E F (Fin p))
    (β : E → Form E (F →L[ℂ] ℂ) (Fin q)) (hβ : HasCompactSupport β) :
    HasCompactSupport (fun x ↦ wedgeFinRealCLM (α x) (β x)) := by
  apply hβ.mono
  intro x hx hzero
  apply hx
  change wedgeFinRealCLM (α x) (β x)=0
  rw [hzero]
  exact (wedgeFinRealCLM (α x)).map_zero

theorem wedgeFin_contDiff (α : E → Form E F (Fin p))
    (β : E → Form E (F →L[ℂ] ℂ) (Fin q)) (hα : ContDiff ℝ ∞ α) (hβ : ContDiff ℝ ∞ β) :
    ContDiff ℝ ∞ (fun x ↦ wedgeFinRealCLM (α x) (β x)) :=
  ((wedgeFinRealCLM (E := E) (F := F) (p := p) (q := q)).contDiff.comp hα).clm_apply hβ

end ANNS.ExteriorPairing

namespace ANNS.ExteriorFormalAdjoint
open ExteriorPairing BoxFormStokes

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    [IsScalarTower ℝ ℂ F] [FiniteDimensional ℂ F] {p q : ℕ}

abbrev Space (p q : ℕ) := Fin (p+q+1) → ℝ

local instance : NormedAddCommGroup (F →L[ℂ] ℂ) := inferInstance
local instance : NormedSpace ℝ (F →L[ℂ] ℂ) := inferInstance
local instance : NormedSpace ℂ (F →L[ℂ] ℂ) := inferInstance
local instance : NormedAddCommGroup (ConnectionForms.OneForm (Space p q) F) := inferInstance
local instance : NormedSpace ℝ (ConnectionForms.OneForm (Space p q) F) := inferInstance
local instance : NormedAddCommGroup (ConnectionForms.OneForm (Space p q) (F →L[ℂ] ℂ)) := inferInstance
local instance : NormedSpace ℝ (ConnectionForms.OneForm (Space p q) (F →L[ℂ] ℂ)) := inferInstance

def leftDensity (A : Space p q → ConnectionForms.OneForm (Space p q) F)
    (α : Space p q → Form (Space p q) F (Fin p))
    (β : Space p q → Form (Space p q) (F →L[ℂ] ℂ) (Fin q)) (x : Space p q) : ℂ :=
  coefficient (frame (p+q) ∘ ExteriorProduct.leftSumEquiv p q)
    (ConnectionForms.covariantExterior _ F p A α x) (β x)

def rightDensity (A : Space p q → ConnectionForms.OneForm (Space p q) F)
    (α : Space p q → Form (Space p q) F (Fin p))
    (β : Space p q → Form (Space p q) (F →L[ℂ] ℂ) (Fin q)) (x : Space p q) : ℂ :=
  coefficient (frame (p+q) ∘ ExteriorProduct.rightSumEquiv p q) (α x)
    (ConnectionForms.covariantExterior _ (F →L[ℂ] ℂ) q
      (fun y ↦ ConnectionForms.dualOneForm _ F (A y)) β x)

variable (A : Space p q → ConnectionForms.OneForm (Space p q) F)
    (α : Space p q → Form (Space p q) F (Fin p))
    (β : Space p q → Form (Space p q) (F →L[ℂ] ℂ) (Fin q))
    (hA : ContDiff ℝ ∞ A) (hα : ContDiff ℝ ∞ α) (hβ : ContDiff ℝ ∞ β)
    (hK : HasCompactSupport β)

include hα hβ in
theorem differential_density (x : Space p q) :
    extDeriv (fun y ↦ wedgeFinRealCLM (α y) (β y)) x (frame (p+q))=
      leftDensity A α β x+(-1 : ℂ)^p*rightDensity A α β x := by
  rw [covariantExterior_wedge A α β ((hα.differentiable (by simp)) x) ((hβ.differentiable (by simp)) x)]
  simp only [ContinuousAlternatingMap.add_apply,ContinuousAlternatingMap.smul_apply,
    reindex_apply,wedge_apply,← coefficient_eq_wedge,zsmul_eq_mul,Int.cast_pow,Int.cast_neg,Int.cast_one]
  rfl

include hA hα hβ hK in
omit [FiniteDimensional ℂ F] in
theorem densities_integrable : Integrable (leftDensity A α β) ∧ Integrable (rightDensity A α β) := by
  have hDα : ContDiff ℝ ∞ (ConnectionForms.covariantExterior _ F p A α) := contDiffOn_univ.mp
    (ConnectionForms.covariantExterior_smooth _ F p isOpen_univ A α hA.contDiffOn hα.contDiffOn)
  let B := fun y ↦ ConnectionForms.dualOneForm (Space p q) F (A y)
  have hB : ContDiff ℝ ∞ B := (ConnectionForms.dualOneForm (Space p q) F).contDiff.comp hA
  have hDβ : ContDiff ℝ ∞ (ConnectionForms.covariantExterior _ (F →L[ℂ] ℂ) q B β) := contDiffOn_univ.mp
    (ConnectionForms.covariantExterior_smooth _ (F →L[ℂ] ℂ) q isOpen_univ B β hB.contDiffOn hβ.contDiffOn)
  have hKDβ : HasCompactSupport (ConnectionForms.covariantExterior _ (F →L[ℂ] ℂ) q B β) :=
    hK.of_isClosed_subset (isClosed_tsupport _) (ConnectionForms.covariantExterior_tsupport _ _ q B β)
  constructor
  · exact (((coefficient _).continuous.comp hDα.continuous).clm_apply hβ.continuous).integrable_of_hasCompactSupport
      (coefficient_hasCompactSupport _ _ β hK)
  · exact (((coefficient _).continuous.comp hα.continuous).clm_apply hDβ.continuous).integrable_of_hasCompactSupport
      (coefficient_hasCompactSupport _ α _ hKDβ)

include hA hα hβ hK in
theorem integral_leibniz_zero :
    (∫ x,leftDensity A α β x)+(-1 : ℂ)^p*(∫ x,rightDensity A α β x)=0 := by
  obtain ⟨hL,hR⟩ := densities_integrable A α β hA hα hβ hK
  rw [← integral_const_mul,← integral_add hL (hR.const_mul _)]
  calc
    _=∫ x,extDeriv (fun y ↦ wedgeFinRealCLM (α y) (β y)) x (frame (p+q)) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun x ↦ (differential_density A α β hα hβ x).symm)
    _=0 := compact_stokes _ (wedgeFin_contDiff α β hα hβ) (wedgeFin_hasCompactSupport α β hK)

include hA hα hβ hK in
theorem formal_adjoint :
    (∫ x,leftDensity A α β x)=(-1 : ℂ)^(p+1)*(∫ x,rightDensity A α β x) := by
  rw [pow_succ,mul_neg_one,neg_mul]
  exact eq_neg_of_add_eq_zero_left (integral_leibniz_zero A α β hA hα hβ hK)

include hA hα hβ hK in
theorem halfSpace_green (i : Fin (p+q+1)) :
    (∫ x in halfSpace i,leftDensity A α β x)+
        (-1 : ℂ)^p*(∫ x in halfSpace i,rightDensity A α β x)=
      -(∫ y : Fin (p+q) → ℝ,faceCoefficient (p+q) i
        (wedgeFinRealCLM (α (i.insertNth 0 y)) (β (i.insertNth 0 y)))) := by
  obtain ⟨hL,hR⟩ := densities_integrable A α β hA hα hβ hK
  rw [← integral_const_mul,← integral_add hL.integrableOn (hR.integrableOn.const_mul _)]
  calc
    _=∫ x in halfSpace i,extDeriv (fun y ↦ wedgeFinRealCLM (α y) (β y)) x (frame (p+q)) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun x ↦ (differential_density A α β hα hβ x).symm)
    _=_ := halfSpace_stokes i _ (wedgeFin_contDiff α β hα hβ) (wedgeFin_hasCompactSupport α β hK)

end ANNS.ExteriorFormalAdjoint
