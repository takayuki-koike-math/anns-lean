module

public import ANNS.ChapterI.EllipticChartFourier
public import ANNS.ChapterI.EllipticL2Domination

/-! # The principal system with coefficients frozen at a chart point

Fourier transformation intertwines the physical differential expression
and the matrix symbol appearing in the native definition of ellipticity.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology MeasureTheory
open scoped ContDiff

namespace ANNS.EllipticLocal
open SmoothFields SmoothPartials CoordinatePDE WeakJets CompactSobolev

open scoped FourierTransform SchwartzMap RealInnerProductSpace
open LineDeriv

variable {n r m : ℕ}

abbrev TopIndex (n r m : ℕ) := MultiIndex n m × Fin r

def entry (A : Coefficients n r m) (x : Chart n) (a : Fin r) (z : TopIndex n r m) : ℂ :=
  A ⟨Fin.last m,z.1⟩ x a z.2

def frozen (A : Coefficients n r m) (x : Chart n) (f : Fin r → Cut n) (a : Fin r) : L2Chart n :=
  ∑ z : TopIndex n r m,entry A x a z • jet z.1 (f z.2)

def principal (A : Coefficients n r m) (f : Fin r → Chart n → ℂ) (a : Fin r) (y : Chart n) : ℂ :=
  ∑ z : TopIndex n r m,entry A y a z *
    coordinatePartial (Pi.basisFun ℝ (Fin n)) z.1 (f z.2) y

def hat (f : Fin r → Cut n) (y : Euclidean n) (b : Fin r) : ℂ := 𝓕 (liftTest (f b)) y

theorem frozen_fourier (A : Coefficients n r m) (x : Chart n) (f : Fin r → Cut n) (a : Fin r) :
    chartFourier n (frozen A x f a) =ᵐ[volume] fun y ↦ angularUnit ^ m *
      symbol A x (realCovector (frequency (directions n) y)) (hat f y) a := by
  rw [frozen,map_sum]
  refine (sum_ae volume _ _
    (fun z y ↦ entry A x a z * (angularUnit ^ m *
      monomial z.1 (realCovector (frequency (directions n) y)) * hat f y z.2)) ?_).trans ?_
  · intro z
    rw [map_smul]
    filter_upwards [Lp.coeFn_smul (entry A x a z) (chartFourier n (jet z.1 (f z.2))),
      chartFourier_jet_ae z.1 (f z.2)] with y hy hz
    rw [hy,Pi.smul_apply,hz,smul_eq_mul]
    rfl
  · filter_upwards [] with y
    rw [symbol_apply,Fintype.sum_prod_type,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro α _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    simp only [entry]
    ring

theorem jet_ae (α : MultiIndex n m) (f : Cut n) :
    jet α f =ᵐ[volume] coordinatePartial (Pi.basisFun ℝ (Fin n)) α f.val.val :=
  partialL2_ae _ _ _ _

theorem frozen_ae (A : Coefficients n r m) (x : Chart n) (f : Fin r → Cut n) (a : Fin r) :
    frozen A x f a =ᵐ[volume] fun y ↦ ∑ z : TopIndex n r m,
      entry A x a z * coordinatePartial (Pi.basisFun ℝ (Fin n)) z.1 (f z.2).val.val y := by
  apply sum_ae
  intro z
  filter_upwards [Lp.coeFn_smul (entry A x a z) (jet z.1 (f z.2)),jet_ae z.1 (f z.2)]
    with y hy hz
  rw [hy,Pi.smul_apply,hz,smul_eq_mul]

end ANNS.EllipticLocal
