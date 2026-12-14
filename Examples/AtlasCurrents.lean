import ANNS.ChapterI.LocalFormCurrentInjection
import ANNS.ChapterI.OrientedAtlasChanges
import ANNS.ChapterI.PairedAtlasIntegral
import ANNS.ChapterI.SmoothSimplexCurrents

/-! General-degree injectivity, concrete global coordinate integration and
a near-simplex current evaluated on a possibly unbounded smooth form. -/

noncomputable section
open Set Function MeasureTheory Topology TopologicalSpace
open scoped ContDiff Manifold
open ANNS.ExteriorPairing

namespace AtlasCurrentsExample

abbrev Plane := (Fin 1 ⊕ Fin 1) → ℝ
def basis : Module.Basis (Fin 1 ⊕ Fin 1) ℝ Plane := Pi.basisFun ℝ _

-- Equality of actual one-form currents detects equality of L1 a.e. classes.
example (α β : localL1Forms (F := ℂ) (ι := Fin 1) (volume : Measure Plane) ⊤)
    (h : localL1FormCurrent volume ⊤ basis α=localL1FormCurrent volume ⊤ basis β) : α=β :=
  localL1FormCurrent_injective basis volume ⊤ h

def charts : Unit → OpenPartialHomeomorph Plane Plane := fun _ ↦ chartAt Plane 0

theorem oriented : ANNS.OrientedAtlasIntegral.OrientedCover charts where
  smooth _ := IsManifold.chart_mem_maximalAtlas 0
  covers x := ⟨(),mem_univ x⟩
  positive := by
    intro i j y _
    change 0 < (fderiv ℝ (id : Plane → Plane) y).det
    rw [fderiv_id]
    change (0 : ℝ) < (LinearMap.id : Plane →ₗ[ℝ] Plane).det
    simp

-- On the identity atlas, different compact support bounds give the same integral.
example (K L : Compacts Plane) (f : Plane → ℂ) (hf : LocallyIntegrable f volume)
    (hK : ∀ x,x ∉ K → f x=0) (hL : ∀ x,x ∉ L → f x=0) :
    ANNS.OrientedAtlasIntegral.integral charts volume oriented K (fun _ ↦ f)=
      ANNS.OrientedAtlasIntegral.integral charts volume oriented L (fun _ ↦ f) := by
  apply ANNS.OrientedAtlasIntegral.integral_support_independent
  · exact fun _ ↦ hf.locallyIntegrableOn _
  · exact fun _ y _ h ↦ hK y h
  · exact fun _ y _ h ↦ hL y h
  · intro i j y _
    change f y=(fderiv ℝ (id : Plane → Plane) y).det • f y
    rw [fderiv_id]
    change f y=(LinearMap.id : Plane →ₗ[ℝ] Plane).det • f y
    simp

def nearSegment : ANNS.SmoothSimplexCurrents.NearSimplex ℝ 1 where
  map x := x 0
  neighborhood := {x | -1 < x 0 ∧ x 0 < 2}
  isOpen := by
    have hc : Continuous (fun x : Fin 1 → ℝ ↦ x 0) := continuous_apply 0
    have hl : IsOpen {x : Fin 1 → ℝ | (-1 : ℝ) < x 0} :=
      isOpen_lt (show Continuous (fun _ : Fin 1 → ℝ ↦ (-1 : ℝ)) from continuous_const) hc
    have hr : IsOpen {x : Fin 1 → ℝ | x 0 < (2 : ℝ)} :=
      isOpen_lt hc (show Continuous (fun _ : Fin 1 → ℝ ↦ (2 : ℝ)) from continuous_const)
    exact hl.inter hr
  contains := by
    intro x hx
    have h₀ := hx.1 (0 : Fin 1)
    have h₁ := (ANNS.SimplexCurrents.simplex_subset_cube 1 hx).2 (0 : Fin 1)
    change x 0 ≤ 1 at h₁
    constructor <;> linarith
  smooth := by
    apply ContDiff.contDiffOn
    fun_prop

def growingForm (a : Form ℝ ℂ (Fin 1)) : ANNS.SmoothFields.Space ℝ (Form ℝ ℂ (Fin 1)) :=
  ANNS.SmoothFields.ofContDiff ℝ _ (fun x : ℝ ↦ x • a) (by fun_prop)

-- No boundedness or compact-support premise is imposed on this linearly growing form.
example (a : Form ℝ ℂ (Fin 1)) :
    ANNS.SmoothSimplexCurrents.current nearSegment (growingForm a)=
      ∫ x in ANNS.SimplexCurrents.simplex 1,
        (x 0 • a) (fun i ↦ fderiv ℝ nearSegment.map x (Pi.single i 1)) :=
  ANNS.SmoothSimplexCurrents.current_apply nearSegment (growingForm a)

end AtlasCurrentsExample
