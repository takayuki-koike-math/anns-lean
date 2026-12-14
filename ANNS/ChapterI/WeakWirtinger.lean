module

public import ANNS.ChapterI.ConstantWeakOperators
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Actual multidimensional weak Wirtinger derivatives

The real and imaginary coordinate directions of complex Euclidean space
give d-bar = (D_x + i D_y)/2. Its maximal L2 realization is defined directly
by this distributional combination. Separate real weak derivatives are not
assumed to be in L2. Normalized mollification preserves this actual graph.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology MeasureTheory LineDeriv
open scoped ContDiff SchwartzMap

namespace ANNS.WeakWirtinger

abbrev Space (n : ℕ) := EuclideanSpace ℂ (Fin n)

def realDirection {n : ℕ} (j : Fin n) : Space n := EuclideanSpace.single j 1

def imagDirection {n : ℕ} (j : Fin n) : Space n := EuclideanSpace.single j Complex.I

def coefficients : Fin 2 → ℂ := ![1/2,Complex.I/2]

def words {n : ℕ} (j : Fin n) : Fin 2 → List (Space n) := ![[realDirection j],[imagDirection j]]

def dbar {n : ℕ} (j : Fin n) : Operator.Map (Lp ℂ 2 (volume : Measure (Space n)))
    (Lp ℂ 2 (volume : Measure (Space n))) := ConstantWeak.realization coefficients (words j) volume

theorem distribution_formula {n : ℕ} (j : Fin n) (T : 𝓢'(Space n,ℂ)) :
    ConstantWeak.distributionOperator coefficients (words j) T=
      (1/2 : ℂ) • (lineDerivOp (realDirection j) T+Complex.I • lineDerivOp (imagDirection j) T) := by
  simp only [ConstantWeak.distributionOperator,Fin.sum_univ_two,
    coefficients,words,Matrix.cons_val_zero,Matrix.cons_val_one]
  change (1/2 : ℂ) • lineDerivOp (realDirection j) T+(Complex.I/2) • lineDerivOp (imagDirection j) T=_
  rw [smul_add,smul_smul]
  congr 1
  congr 1
  ring

theorem graph_iff {n : ℕ} (j : Fin n) (u v : Lp ℂ 2 (volume : Measure (Space n))) :
    (u,v) ∈ (dbar j).graph ↔
      (1/2 : ℂ) • (lineDerivOp (realDirection j) (Lp.toTemperedDistributionCLM ℂ volume 2 u)+
        Complex.I • lineDerivOp (imagDirection j) (Lp.toTemperedDistributionCLM ℂ volume 2 u))=
      Lp.toTemperedDistributionCLM ℂ volume 2 v := by
  rw [dbar,ConstantWeak.realization_graph,ConstantWeak.mem_graph,distribution_formula]

theorem closed {n : ℕ} (j : Fin n) : (dbar j).IsClosed :=
  ConstantWeak.realization_closed coefficients (words j) volume

theorem dense {n : ℕ} (j : Fin n) :
    Dense ((dbar j).domain : Set (Lp ℂ 2 (volume : Measure (Space n)))) :=
  ConstantWeak.realization_dense coefficients (words j) volume

theorem schwartz_formula {n : ℕ} (j : Fin n) (f : 𝓢(Space n,ℂ)) (x : Space n) :
    ConstantWeak.schwartzOperator coefficients (words j) f x=
      (1/2 : ℂ)*(fderiv ℝ f x (realDirection j)+Complex.I*fderiv ℝ f x (imagDirection j)) := by
  simp only [ConstantWeak.schwartzOperator,Fin.sum_univ_two,
    coefficients,words,Matrix.cons_val_zero,Matrix.cons_val_one]
  change (1/2 : ℂ)*fderiv ℝ f x (realDirection j)+(Complex.I/2)*fderiv ℝ f x (imagDirection j)=_
  ring

theorem schwartz_graph {n : ℕ} (j : Fin n) (f : 𝓢(Space n,ℂ)) :
    (f.toLp 2 volume,(ConstantWeak.schwartzOperator coefficients (words j) f).toLp 2 volume) ∈
      (dbar j).graph := by
  rw [dbar,ConstantWeak.realization_graph]
  exact ConstantWeak.schwartz_graph coefficients (words j) volume f

theorem mollify_graph {n : ℕ} (j : Fin n) (θ : Space n → ℝ) (hc : Continuous θ)
    (hs : HasCompactSupport θ) (hn : ∀ y,0 ≤ θ y) (hm : ∫ y,θ y=1)
    {u v : Lp ℂ 2 (volume : Measure (Space n))} (h : (u,v) ∈ (dbar j).graph) :
    (EuclideanMollifiers.mollify volume θ u,EuclideanMollifiers.mollify volume θ v) ∈ (dbar j).graph := by
  rw [dbar,ConstantWeak.realization_graph] at h ⊢
  exact ConstantWeak.graph_mollify coefficients (words j) volume θ hc hs hn hm h

theorem mollify_graph_tendsto (n : ℕ) {ι : Type*} (θ : ι → Space n → ℝ)
    (hc : ∀ i,Continuous (θ i)) (hk : ∀ i,HasCompactSupport (θ i))
    (hn : ∀ i y,0 ≤ θ i y) (hm : ∀ i,∫ y,θ i y=1)
    (l : Filter ι) (r : ι → ℝ) (hr : Tendsto r l (𝓝 0))
    (hs : ∀ i y,θ i y ≠ 0 → ‖y‖ ≤ r i)
    (u : Lp ℂ 2 (volume : Measure (Space n))) (g : Fin n → Lp ℂ 2 (volume : Measure (Space n)))
    (hg : ∀ j,(u,g j) ∈ (dbar j).graph) :
    (∀ i j,(EuclideanMollifiers.mollify volume (θ i) u,
      EuclideanMollifiers.mollify volume (θ i) (g j)) ∈ (dbar j).graph) ∧
    Tendsto (fun i ↦ (EuclideanMollifiers.mollify volume (θ i) u,
      fun j ↦ EuclideanMollifiers.mollify volume (θ i) (g j))) l (𝓝 (u,g)) := by
  refine ⟨fun i j ↦ mollify_graph j (θ i) (hc i) (hk i) (hn i) (hm i) (hg j),?_⟩
  exact (EuclideanMollifiers.mollify_tendsto volume θ hc hk hn hm l r hr hs u).prodMk_nhds
    (tendsto_pi_nhds.mpr (fun j ↦ EuclideanMollifiers.mollify_tendsto volume θ hc hk hn hm l r hr hs (g j)))

end ANNS.WeakWirtinger
