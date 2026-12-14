module

public import ANNS.ChapterI.ManifoldFormOperators
public import ANNS.ChapterI.CompactSmoothPartitions

/-! # Scalar form localization and finite reconstruction on ambient manifolds
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.EmbeddedBoundary
open ManifoldExteriorDerivative ManifoldSimplexCurrents ManifoldFormMaps

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] {p : ℕ}

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))

local instance instModelAdd (p : ℕ) : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instModelComplex (p : ℕ) : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instModelReal (p : ℕ) : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instFiberAdd (p : ℕ) : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) (Trivial M (Fin 1 → ℂ)) (Fin p) x) :=
  fun _ ↦ inferInstance

variable (w : C^∞⟮𝓘(ℝ,E),M;𝓘(ℝ),ℝ⟯)

def weight (f : SmoothForms (m := p) A) : SmoothForms (m := p) A :=
  ofScalarSection A (fun x ↦ w x • scalarForm A f x) (by
    intro j
    have hw : ContDiffOn ℝ ∞ (fun y ↦ w ((A.chart j).symm y)) (A.chart j).target :=
      contMDiffOn_iff_contDiffOn.mp
        (w.property.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas (A.modelCover.chart_smooth j)))
    exact (hw.smul (coordinate_smooth A f j)).congr (fun y _ ↦ by ext v; rfl))

theorem weight_scalar (f : SmoothForms (m := p) A) :
    scalarForm A (weight A w f) = fun x ↦ w x • scalarForm A f x :=
  scalarForm_ofScalarSection A _ _

theorem weight_eval (f : SmoothForms (m := p) A) (x : M) (v : Fin p → TangentSpace 𝓘(ℝ,E) x) :
    scalarEvaluation A x v (weight A w f) = w x • scalarEvaluation A x v f := by
  rw [scalarEvaluation_apply,weight_scalar]
  rfl

def weightLM : SmoothForms (m := p) A →ₗ[ℂ] SmoothForms (m := p) A where
  toFun := weight A w
  map_add' f g := by
    apply scalar_ext A
    intro x v
    rw [weight_eval,map_add,map_add,weight_eval,weight_eval,smul_add]
  map_smul' z f := by
    apply scalar_ext A
    intro x v
    rw [weight_eval,map_smul,map_smul,weight_eval,smul_comm]
    rfl

def weightCLM : SmoothForms (m := p) A →L[ℂ] SmoothForms (m := p) A where
  toLinearMap := weightLM A w
  cont := continuous_of_scalarEvaluations A A _ (by
    intro x v
    change Continuous (fun f : SmoothForms (m := p) A ↦ scalarEvaluation A x v (weight A w f))
    simp_rw [weight_eval]
    exact (continuous_const (y := w x)).smul (scalarEvaluation A x v).continuous)

theorem scalar_zero (f : SmoothForms (m := p) A) {K : Set M}
    (hf : f ∈ (A.formCover (Fin p)).supported K) {x : M} (hx : x ∉ K) :
    scalarForm A f x=0 := by
  change ScalarLineForms.scalarFormEquiv _ _ ((A.formCover (Fin p)).globalEvaluation x f)=0
  rw [hf x hx,map_zero]

theorem weight_supported (f : SmoothForms (m := p) A) :
    weight A w f ∈ (A.formCover (Fin p)).supported (tsupport w) := by
  intro x hx
  apply (ScalarLineForms.scalarFormEquiv _ _).injective
  rw [map_zero]
  change scalarForm A (weight A w f) x=0
  simp only [weight_scalar,image_eq_zero_of_notMem_tsupport hx]
  ext v
  simp

theorem weight_supported_of_supported (f : SmoothForms (m := p) A) {K : Set M}
    (hf : f ∈ (A.formCover (Fin p)).supported K) :
    weight A w f ∈ (A.formCover (Fin p)).supported K := by
  intro x hx
  apply (ScalarLineForms.scalarFormEquiv _ _).injective
  rw [map_zero]
  change scalarForm A (weight A w f) x=0
  simp only [weight_scalar,scalar_zero A f hf hx]
  ext v
  simp

theorem weight_comm (u : C^∞⟮𝓘(ℝ,E),M;𝓘(ℝ),ℝ⟯) (f : SmoothForms (m := p) A) :
    weight A w (weight A u f) = weight A u (weight A w f) := by
  apply scalar_ext A
  intro x v
  rw [weight_eval,weight_eval,weight_eval,weight_eval,smul_comm]

theorem weight_sum {ι : Type*} {U : ι → Set M} {K : Set M}
    (P : CompactSmoothPartition (E := E) U K) (f : SmoothForms (m := p) A)
    (hf : f ∈ (A.formCover (Fin p)).supported K) :
    ∑ i : P.Index,weight A (P.weight i) f = f := by
  apply scalar_ext A
  intro x v
  rw [map_sum]
  simp_rw [weight_eval]
  rw [← Finset.sum_smul]
  by_cases hx : x ∈ K
  · rw [P.sum_eq_one x hx,one_smul]
  · have hz : scalarEvaluation A x v f=0 := by
      rw [scalarEvaluation_apply,scalar_zero A f hf hx]
      rfl
    rw [hz,smul_zero]

end ANNS.EmbeddedBoundary
