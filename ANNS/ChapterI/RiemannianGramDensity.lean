module

public import Mathlib.Topology.VectorBundle.Riemannian
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Riemannian volume density from genuine coordinate frames

Positive continuous densities are constructed as the square root of the
Gram determinant of inverse trivializations. The determinant transformation
law gives the absolute Jacobian factor, without any orientation assumption.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set Function Topology Bundle Matrix
open scoped Bundle Classical

namespace ANNS.RiemannianDensity

variable {M : Type*} [TopologicalSpace M] {n : ℕ} {B : M → Type*}
    [∀ x,NormedAddCommGroup (B x)] [∀ x,InnerProductSpace ℝ (B x)]
    [TopologicalSpace (TotalSpace (Fin n → ℝ) B)] [FiberBundle (Fin n → ℝ) B]
    [VectorBundle ℝ (Fin n → ℝ) B] [IsContinuousRiemannianBundle (Fin n → ℝ) B]
    (e : Trivialization (Fin n → ℝ) (TotalSpace.proj : TotalSpace (Fin n → ℝ) B → M))
    [MemTrivializationAtlas e]

def frame (x : M) (a : Fin n) : B x := e.symmₗ ℝ x (Pi.basisFun ℝ (Fin n) a)

omit [IsContinuousRiemannianBundle (Fin n → ℝ) B] in
theorem frame_independent {x : M} (hx : x ∈ e.baseSet) : LinearIndependent ℝ (frame e x) := by
  apply (Pi.basisFun ℝ (Fin n)).linearIndependent.map'
  apply LinearMap.ker_eq_bot.mpr
  intro v w h
  have hh := congrArg (e.linearMapAt ℝ x) h
  simpa only [e.linearMapAt_symmₗ hx] using hh

def gramMatrix (x : M) : Matrix (Fin n) (Fin n) ℝ := Matrix.gram ℝ (frame e x)

omit [IsContinuousRiemannianBundle (Fin n → ℝ) B] in
theorem gramMatrix_posDef {x : M} (hx : x ∈ e.baseSet) : (gramMatrix e x).PosDef :=
  Matrix.posDef_gram_of_linearIndependent (frame_independent e hx)

omit [IsContinuousRiemannianBundle (Fin n → ℝ) B] in
theorem frame_continuous (a : Fin n) :
    Continuous (fun x : e.baseSet ↦ (⟨x.val,frame e x a⟩ : TotalSpace (Fin n → ℝ) B)) := by
  have h := e.continuousOn_symm.comp_continuous (continuous_subtypeVal.prodMk continuous_const)
    (fun x : e.baseSet ↦ ⟨x.property,mem_univ (Pi.basisFun ℝ (Fin n) a)⟩)
  exact h.congr (fun x ↦ by simp only [Function.comp_apply,frame,e.symmₗ_apply (R := ℝ) x.property])

theorem gramMatrix_continuousOn : ContinuousOn (gramMatrix e) e.baseSet := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply continuous_pi
  intro a
  apply continuous_pi
  intro b
  exact (frame_continuous e a).inner_bundle (frame_continuous e b)

def density (x : M) : ℝ := Real.sqrt (gramMatrix e x).det

omit [IsContinuousRiemannianBundle (Fin n → ℝ) B] in
theorem density_pos {x : M} (hx : x ∈ e.baseSet) : 0 < density e x :=
  Real.sqrt_pos.mpr (gramMatrix_posDef e hx).det_pos

theorem density_continuousOn : ContinuousOn (density e) e.baseSet := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  exact Real.continuous_sqrt.comp
    (continuousOn_iff_continuous_domRestrict.mp (gramMatrix_continuousOn e)).matrix_det

end ANNS.RiemannianDensity

namespace ANNS.RiemannianDensity

theorem sqrt_det_pullback {n : ℕ} (G J : Matrix (Fin n) (Fin n) ℝ) :
    Real.sqrt (J.transpose*G*J).det=|J.det| * Real.sqrt G.det := by
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]
  rw [show J.det*G.det*J.det=J.det^2*G.det by ring,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]

end ANNS.RiemannianDensity
