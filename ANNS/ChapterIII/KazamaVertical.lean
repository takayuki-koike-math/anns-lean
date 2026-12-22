module

public import ANNS.ChapterIII.KazamaEulerFunction
public import ANNS.ChapterIII.KazamaAtlas
public import ANNS.ChapterIII.PluriharmonicDifferential
public import ANNS.ChapterIII.WirtingerProducts

/-! # ANNS III.2.203. Vertical derivatives of pluriharmonic functions and twisted coordinate changes -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1260000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Kazama.Suspension.Vertical

set_option backward.defeqAttrib.useBackward true
open Set Filter Function Metric ANNS Topology ANNS.ChapterIII
open scoped Topology ContDiff
open ComplexTangent
variable {u z w a : ℂ} {x : ℂ × ℂ} {F G : H 2 → ℂ}
variable {B : Set (ℂ × ℂ)} {r R : ℝ}

abbrev Pluri (B : Set (ℂ × ℂ)) (F : H 2 → ℂ) := Pluriharmonic.On (coords ⁻¹' B) F

def lift (F : H 2 → ℂ) : ℂ × ℂ → ℂ := F ∘ coords.symm

def vertical (F : H 2 → ℂ) (x : ℂ × ℂ) :=
  Wirtinger.D (lift F) x (0,x.2)

theorem real_diff (h : Pluri B F) (hx : x ∈ B) : DifferentiableAt ℝ F (coords.symm x) :=
  (h _ (by simpa using hx : coords.symm x ∈ coords ⁻¹' B)).1.differentiableAt (by decide)

theorem lift_diff (h : Pluri B F) (hx : x ∈ B) : DifferentiableAt ℝ (lift F) x :=
  (real_diff h hx).comp x (coords.symm.differentiableAt.restrictScalars ℝ)

theorem vertical_eq (h : Pluri B F) (hx : x ∈ B) :
    vertical F x = x.2 * Wirtinger.D F (coords.symm x) (coords.symm (0,1)) := by
  unfold vertical lift
  rw [Wirtinger.D_chain (real_diff h hx) coords.symm.differentiableAt,
    coords.symm.hasFDerivAt.fderiv]
  change Wirtinger.D F _ (coords.symm _) = _
  rw [← Wirtinger.D_smul,← map_smul]
  simp

theorem vertical_hol (o : IsOpen B) (h : Pluri B F) : AnalyticOnNhd ℂ (vertical F) B := by
  intro x hx
  have t := Pluriharmonic.analytic_coefficients (o.preimage coords.continuous) h
    (coords.symm (0,1)) (coords.symm x) (by simpa using hx)
  apply (analyticAt_snd.mul (t.comp (coords.symm.analyticAt x))).congr
  filter_upwards [o.eventually_mem hx] with y hy
  exact (vertical_eq h hy).symm

def diagonal (a u : ℂ) : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) :=
  (a • ContinuousLinearMap.fst ℂ ℂ ℂ).prod (u • ContinuousLinearMap.snd ℂ ℂ ℂ)

theorem diagonal_val (a u : ℂ) (x : ℂ × ℂ) : diagonal a u x = twist a u x := rfl

theorem diagonal_vertical (h : Pluri B F) (hx : twist a u x ∈ B) :
    Wirtinger.D (lift F ∘ twist a u) x (0,x.2) = vertical F (twist a u x) := by
  have t := Wirtinger.D_chain (g:=diagonal a u) (x:=x) (lift_diff h hx)
    (diagonal a u).differentiableAt (0,x.2)
  rw [(diagonal a u).hasFDerivAt.fderiv] at t
  have m : diagonal a u (0,x.2) = (0,(twist a u x).2) :=
    Prod.ext (mul_zero a) rfl
  rw [m] at t
  exact t

theorem weight_deriv (f : Space starPlane) (h : x.2 ∈ starPlane) :
    Wirtinger.D (Euler.writeFn f ∘ Prod.snd) x (0,x.2) =
      values starPlane (Euler.weighted f) ⟨x.2,h⟩ := by
  let j := ContinuousLinearMap.snd ℂ ℂ ℂ
  have p : HasDerivAt (Euler.writeFn f) (deriv (Euler.writeFn f) (j x)) (j x) :=
    Euler.D_at f ⟨x.2,h⟩
  have e := Wirtinger.D_chain (g:=j) (x:=x)
    (p.differentiableAt.restrictScalars ℝ) j.differentiableAt (0,x.2)
  rw [j.hasFDerivAt.fderiv,Wirtinger.D_holomorphic p.differentiableAt,
    p.hasFDerivAt.fderiv] at e
  exact e

end ANNS.ChapterIII.Kazama.Suspension.Vertical
