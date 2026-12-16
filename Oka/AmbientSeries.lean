module

public import Oka.BoundedTransfer
public import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! Multiplication and summation of bounded ambient lifts, including normal convergence. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Stein.Piece
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
open AnalyticSheaf Transfer Cartan
variable {X : Type} [TopologicalSpace X]
variable {U W T : Opens X} {I J L : Type} {p : X}
variable {A : Functions X}
variable (P : Piece A) {Y Z : Opens P.D}


variable {P} {a b : Coeff A.R P.inner} {r s : ℝ}

theorem Lift.mono (h : P.Lift a r) (hrs : r ≤ s) : P.Lift a s := by
  obtain ⟨f,hf,hb,he⟩ := h
  exact ⟨f,hf,fun z hz => (hb z hz).trans hrs,he⟩

theorem Lift.mul (ha : P.Lift a r) (hb : P.Lift b s) (hr : 0 ≤ r) :
    P.Lift (a*b) (r*s) := by
  obtain ⟨f,hf,hf',ef⟩ := ha
  obtain ⟨g,hg,hg',eg⟩ := hb
  refine ⟨fun z => f z*g z,hf.mul hg,fun z hz => ?_,fun x => ?_⟩
  · rw [norm_mul]
    exact mul_le_mul (hf' z hz) (hg' z hz) (norm_nonneg _) hr
  · rw [map_mul,ef,eg]

theorem lift_sum [Fintype I] (a : I → Coeff A.R P.inner) (h : ∀ i, P.Lift (a i) r) :
    P.Lift (∑ i, a i) (Fintype.card I * r) := by
  choose f hf hb he using h
  refine ⟨fun z => ∑ i, f i z,?_,fun z hz => ?_,fun x => ?_⟩
  · intro z hz
    exact Finset.analyticAt_fun_sum _ fun i _ => hf i z hz
  · apply (norm_sum_le _ _).trans
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
      (Finset.sum_le_sum (s := Finset.univ) (g := fun _ => r) fun i _ => hb i z hz)
  · simp only [map_sum,he]

theorem lift_series (H : IsStein A) {a : ℕ → Coeff A.R P.inner} {w : ℕ → ℝ}
    (hw : Summable w) (ha : ∀ k, P.Lift (a k) (w k)) :
    ∃ b : Coeff A.R P.inner, ∀ x : P.inner, HasSum (fun k => A.ev x (a k)) (A.ev x b) := by
  choose f hf hb he using ha
  let := FiniteDimensional.proper ℂ P.V
  have hlim := tendstoUniformlyOn_tsum_nat (f := f) hw hb
  have hol : AnalyticOnNhd ℂ (fun x => ∑' k, f k x) P.G := by
    apply Cauchy.analyticOnNhd_of_differentiableOn P.G.isOpen
    exact (Preparation.holomorphic_locally_uniform_limit_fderiv P.G.isOpen
      (fun n => DifferentiableOn.fun_sum (fun i _ => (hf i).differentiableOn))
      hlim.tendstoLocallyUniformlyOn).1
  obtain ⟨b,hb'⟩ := H.calculus P.s P.inner _ (fun _ hx => hol _ hx.2)
  refine ⟨b,fun x => ?_⟩
  simp only [hb',he]
  exact (Summable.of_norm_bounded hw (fun n => hb n _ x.property.2)).hasSum

end Oka.Stein.Piece
