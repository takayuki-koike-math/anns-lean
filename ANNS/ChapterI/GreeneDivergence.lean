module

public import ANNS.ChapterI.GreeneOpenCells
public import ANNS.ChapterI.ContinuationExpression
public import ANNS.ChapterI.EllipticExpressionDerivatives

/-! # I.8.66 — real divergence operators with smooth positive density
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

namespace ANNS.GreeneWu
open EllipticLocal CoordinatePDE

variable {n : ℕ} {U K : Set (Chart n)} {x : Chart n}
    {f g : Chart n → ℝ} {F G : Chart n → ℂ}

/-- The coefficient matrix is the inverse metric in the Laplace–Beltrami case.
We keep the density separate to allow weighted operators as well. -/
structure Divergence (n : ℕ) where
  ρ : Chart n → ℝ
  a : Chart n → Matrix (Fin n) (Fin n) ℝ

/-- Real first derivative in the i-th coordinate of the model. -/
def rd (i : Fin n) (u : Chart n → ℝ) (y : Chart n) : ℝ :=
  fderiv ℝ u y (Pi.basisFun ℝ (Fin n) i)

theorem rd_smooth (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (i : Fin n) :
    ContDiffOn ℝ ∞ (rd i f) U :=
  (hf.fderiv_of_isOpen ho (by simp)).clm_apply contDiffOn_const

theorem rd_congr (h : f =ᶠ[𝓝 x] g) (i : Fin n) : rd i f =ᶠ[𝓝 x] rd i g := by
  filter_upwards [h.eventuallyEq_nhds] with y hy
  unfold rd
  rw [hy.fderiv_eq]

theorem rd_ofReal (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (i : Fin n) :
    EqOn (diff [i] (fun y ↦ (f y : ℂ))) (fun y ↦ (rd i f y : ℂ)) U := by
  intro y hy
  have hd := (hf.contDiffAt (ho.mem_nhds hy)).differentiableAt (by simp)
  exact congrArg (fun z : Chart n →L[ℝ] ℂ ↦ z (Pi.basisFun ℝ (Fin n) i))
    ((Complex.ofRealCLM.hasFDerivAt.comp y hd.hasFDerivAt).fderiv)

namespace Divergence
variable {P : Divergence n}

structure Good (P : Divergence n) (U : Set (Chart n)) : Prop where
  density : ContDiffOn ℝ ∞ P.ρ U
  positive : ∀ x ∈ U,0 < P.ρ x
  smooth : ∀ i j,ContDiffOn ℝ ∞ (fun x ↦ P.a x i j) U
  definite : ∀ x ∈ U,(P.a x).PosDef

theorem Good.mono (h : P.Good U) (hs : K ⊆ U) : P.Good K :=
  ⟨h.density.mono hs,fun _ hy ↦ h.positive _ (hs hy),
    fun i j ↦ (h.smooth i j).mono hs,fun _ hy ↦ h.definite _ (hs hy)⟩

def coeff (P : Divergence n) (i j : Fin n) (y : Chart n) := P.ρ y * P.a y i j

def flux (P : Divergence n) (f : Chart n → ℝ) (i j : Fin n) (y : Chart n) :=
  P.coeff i j y * rd j f y

/-- Positive sign convention, the negative of the divergence of the gradient. -/
def delta (P : Divergence n) (f : Chart n → ℝ) (y : Chart n) :=
  -(P.ρ y)⁻¹ * ∑ i,∑ j,rd i (P.flux f i j) y

def energy (P : Divergence n) (f g : Chart n → ℝ) (y : Chart n) :=
  ∑ i,∑ j,P.a y i j * rd i f y * rd j g y

def cDelta (P : Divergence n) (F : Chart n → ℂ) (y : Chart n) :=
  (-(P.ρ y)⁻¹ : ℝ) * ∑ i,∑ j,diff [i] (fun z ↦ (P.coeff i j z : ℂ) * diff [j] F z) y

theorem Good.coeff (h : P.Good U) (i j : Fin n) : ContDiffOn ℝ ∞ (P.coeff i j) U :=
  h.density.mul (h.smooth i j)

theorem Good.flux (h : P.Good U) (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (i j : Fin n) :
    ContDiffOn ℝ ∞ (P.flux f i j) U := (h.coeff i j).mul (rd_smooth ho hf j)

theorem Good.delta (h : P.Good U) (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (P.delta f) U :=
  (h.density.inv (fun _ hy ↦ (h.positive _ hy).ne')).neg.mul
    (ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun j _ ↦ rd_smooth ho (h.flux ho hf i j) i)

theorem Good.energy (h : P.Good U) (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (hg : ContDiffOn ℝ ∞ g U) : ContDiffOn ℝ ∞ (P.energy f g) U :=
  ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun j _ ↦
    ((h.smooth i j).mul (rd_smooth ho hf i)).mul (rd_smooth ho hg j)

theorem delta_congr (P : Divergence n) (h : f =ᶠ[𝓝 x] g) : P.delta f x = P.delta g x := by
  unfold delta
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    (rd_congr (show P.flux f i j =ᶠ[𝓝 x] P.flux g i j from
      (rd_congr h j).mono fun _ hy ↦ congrArg (_ * ·) hy) i).eq_of_nhds

theorem Good.cDelta (h : P.Good U) (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) :
    EqOn (P.cDelta (fun y ↦ (f y : ℂ))) (fun y ↦ (P.delta f y : ℂ)) U := by
  intro y hy
  simp only [Divergence.cDelta,Divergence.delta,Complex.ofReal_mul,Complex.ofReal_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  refine (diff_congr ho ?_ [i] hy).trans (rd_ofReal ho (h.flux ho hf i j) i hy)
  intro z hz
  simp only [rd_ofReal ho hf j hz,Divergence.flux,Complex.ofReal_mul]

end Divergence

end ANNS.GreeneWu
