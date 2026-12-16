module

public import Oka.Split
public import Oka.Runge

/-! The Cauchy splitting commutator is a regular integral operator.
Only its kernel, a divided difference, needs to be approximated. -/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology ContDiff Classical
namespace Oka.Cartan
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
open Metric Complex MeasureTheory
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]


structure PathData (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] where
  e : V
  z : V → ℂ
  hol : ∀ x, AnalyticAt ℂ z x
  repl : ∀ x t, z (shifted e z x t) = t
  a : ℝ
  b : ℝ
  le : a ≤ b

variable [FiniteDimensional ℂ V]
variable (P : PathData V) {p : V} {m f g : V → ℂ} {k l : V × ℂ → ℂ}

namespace PathData

def κ : ℂ := 2 * Real.pi * Complex.I

theorem κ_ne : κ ≠ 0 := by simp [κ,Real.pi_ne_zero]

abbrev J := Icc P.a P.b
abbrev path (x : V) (t : ℂ) := shifted P.e P.z x t
abbrev along (f : V → ℂ) (p : V) := Across P.e P.z f P.a P.b p

def integrate (k : V × ℂ → ℂ) (f : V → ℂ) (p : V) :=
  ∫ t : ℝ in P.a..P.b, k (p,t) * f (P.path p t)

def kernel (m : V → ℂ) (q : V × ℂ) := slopeAt P.e m q.1 (q.2 - P.z q.1) / κ

def up (f : V → ℂ) (p : V) := upper P.e P.z f P.a P.b p / κ
def dn (f : V → ℂ) (p : V) := lower P.e P.z f P.a P.b p / κ

omit [FiniteDimensional ℂ V] in
theorem repeat_path (p : V) (s t : ℂ) : P.path (P.path p s) t = P.path p t := by
  unfold path
  simp only [shifted]
  rw [show P.z (p + (s - P.z p) • P.e) = s from P.repl p s,
    add_assoc,← add_smul,sub_add_sub_cancel']

omit [FiniteDimensional ℂ V] in
theorem path_hol (q : V × ℂ) : AnalyticAt ℂ (fun x : V × ℂ => P.path x.1 x.2) q :=
  analyticAt_fst.add ((analyticAt_snd.sub ((P.hol _).comp_of_eq analyticAt_fst rfl)).smul
    analyticAt_const)

omit [FiniteDimensional ℂ V] in
theorem path_cont : Continuous (fun x : V × ℝ => P.path x.1 x.2) :=
  (continuous_iff_continuousAt.mpr (fun q => (P.path_hol q).continuousAt)).comp
    (continuous_fst.prodMk (continuous_ofReal.comp continuous_snd))

theorem kernel_hol {t : ℂ} (h : AnalyticAt ℂ m p) (h' : AnalyticAt ℂ m (P.path p t)) :
    AnalyticAt ℂ (P.kernel m) (p,t) :=
  ((slope_hol h (t - P.z p) h').comp_of_eq
    (f := fun q : V × ℂ => (q.1,q.2-P.z q.1))
    (analyticAt_fst.prod (analyticAt_snd.sub ((P.hol p).comp_of_eq analyticAt_fst rfl))) rfl).div
      analyticAt_const κ_ne

theorem int_hol (hk : ∀ t ∈ P.J, AnalyticAt ℂ k (p,(t:ℂ))) (hf : P.along f p) :
    AnalyticAt ℂ (P.integrate k f) p := by
  apply analytic_integral P.le (fun q => k q * f (P.path q.1 q.2))
  exact fun t ht => (hk _ ht).mul ((hf _ ht).comp_of_eq (P.path_hol (p,(t:ℂ))) rfl)

omit [FiniteDimensional ℂ V] in
theorem integrable (hk : ∀ t ∈ P.J, AnalyticAt ℂ k (p,(t:ℂ))) (hf : P.along f p) :
    IntervalIntegrable (fun t : ℝ => k (p,t) * f (P.path p t)) volume P.a P.b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le P.le]
  intro t ht
  have hh : ContinuousAt (fun x : V × ℂ => k x * f (P.path x.1 x.2)) (p,t) :=
    ((hk _ ht).mul ((hf _ ht).comp_of_eq (P.path_hol (p,(t:ℂ))) rfl)).continuousAt
  exact (ContinuousAt.comp (f := fun t : ℝ => (p,(t:ℂ))) hh
    (continuous_const.prodMk continuous_ofReal).continuousAt).continuousWithinAt

omit [FiniteDimensional ℂ V] in
theorem int_sub (hk : ∀ t ∈ P.J, AnalyticAt ℂ k (p,(t:ℂ)))
    (hl : ∀ t ∈ P.J, AnalyticAt ℂ l (p,(t:ℂ))) (hf : P.along f p) :
    P.integrate k f p - P.integrate l f p = P.integrate (k-l) f p := by
  unfold integrate
  rw [← intervalIntegral.integral_sub (P.integrable hk hf) (P.integrable hl hf)]
  simp only [Pi.sub_apply,sub_mul]

end PathData

end Oka.Cartan
