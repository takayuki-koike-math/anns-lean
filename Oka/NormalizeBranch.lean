module

public import Oka.NormalizeDenominator

/-! Geometric points obtained by simultaneous weak limits, without fixing an embedding or representatives of branches. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {p x y : X} {U D : Opens X} {f g : X → ℂ}
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable [NormedAddCommGroup W] [NormedSpace ℂ W]
variable {Z : Set V} {T : Set W} {u : X → V} {v : V → X}
variable {I : Type} [Fintype I]
variable {L : Filter X}

/-- A simultaneous system of limits of all weak germs along one nonempty filter
approaching the centre through the regular locus. The filter is not part of the point. -/
structure Branch (A : Functions X) where
  base : X
  val : (X → ℂ) → ℂ
  off : ∀ f, ¬Weak A base f → val f = 0
  realize : ∃ L : Filter X, NeBot L ∧ L ≤ 𝓝[reg A] base ∧
    ∀ f, Weak A base f → Tendsto f L (𝓝 (val f))

namespace Branch
variable (w : Branch A) {z : Branch A}

def approach : Filter X := w.realize.choose

instance nonempty_approach : NeBot w.approach := w.realize.choose_spec.1

theorem approaches : w.approach ≤ 𝓝[reg A] w.base := w.realize.choose_spec.2.1

theorem to_base : w.approach ≤ 𝓝 w.base := w.approaches.trans nhdsWithin_le_nhds

theorem to_reg : ∀ᶠ x in w.approach, x ∈ reg A :=
  Filter.Eventually.filter_mono w.approaches self_mem_nhdsWithin

theorem tends (h : Weak A w.base f) : Tendsto f w.approach (𝓝 (w.val f)) :=
  w.realize.choose_spec.2.2 f h

theorem eval_hol (h : Hol A w.base f) : w.val f = f w.base :=
  tendsto_nhds_unique (w.tends h.weak) (h.continuousAt.mono_left w.to_base)

theorem eval_congr (h : Weak A w.base f) (e : f =ᶠ[𝓝[reg A] w.base] g) :
    w.val f = w.val g :=
  tendsto_nhds_unique ((w.tends h).congr' (e.filter_mono w.approaches)) (w.tends (h.congr e))

theorem ext (h : w.base = z.base) (e : ∀ f, Weak A w.base f → w.val f = z.val f) : w = z := by
  have j : w.val = z.val := by
    funext f
    by_cases a : Weak A w.base f
    · exact e f a
    exact (w.off f a).trans (z.off f (h ▸ a)).symm
  cases w
  cases z
  cases h
  cases j
  rfl

theorem unique_regular (h : w.base = z.base) (t : w.base ∈ reg A) : w = z := by
  apply w.ext h
  intro f hf
  have r := hf.hol t
  rw [w.eval_hol r,z.eval_hol (show Hol A z.base f by rwa [← h]),h]
end Branch
end Oka.Grauert.Normalize
