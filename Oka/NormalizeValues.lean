module

public import Oka.NormalizeLimits

/-! Arithmetic and bounds for the values of weak germs on a branch. -/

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

namespace Branch
variable (w : Branch A)

theorem eval_add (h : Weak A w.base f) (k : Weak A w.base g) :
    w.val (f+g) = w.val f + w.val g :=
  tendsto_nhds_unique (w.tends (h.add k)) ((w.tends h).add (w.tends k))

theorem eval_mul (h : Weak A w.base f) (k : Weak A w.base g) :
    w.val (f*g) = w.val f * w.val g :=
  tendsto_nhds_unique (w.tends (h.mul k)) ((w.tends h).mul (w.tends k))

theorem eval_sub (h : Weak A w.base f) (k : Weak A w.base g) :
    w.val (f-g) = w.val f - w.val g :=
  tendsto_nhds_unique (w.tends (h.sub k)) ((w.tends h).sub (w.tends k))

theorem eval_neg (h : Weak A w.base f) : w.val (-f) = -w.val f :=
  tendsto_nhds_unique (w.tends h.neg) (w.tends h).neg

theorem eval_sum {ι : Type} (s : Finset ι) (F : ι → X → ℂ)
    (h : ∀ i ∈ s, Weak A w.base (F i)) :
    w.val (fun x => ∑ i ∈ s, F i x) = ∑ i ∈ s, w.val (F i) :=
  tendsto_nhds_unique (w.tends (weak_sum s F h))
    (tendsto_finsetSum s fun i hi => w.tends (h i hi))

theorem eval_prod {ι : Type} (s : Finset ι) (F : ι → X → ℂ)
    (h : ∀ i ∈ s, Weak A w.base (F i)) :
    w.val (fun x => ∏ i ∈ s, F i x) = ∏ i ∈ s, w.val (F i) :=
  tendsto_nhds_unique (w.tends (weak_prod s F h))
    (tendsto_finsetProd s fun i hi => w.tends (h i hi))

theorem eval_bound (h : Weak A w.base f) {b : ℝ}
    (e : ∀ᶠ x in 𝓝[reg A] w.base, ‖f x‖ ≤ b) : ‖w.val f‖ ≤ b :=
  le_of_tendsto (w.tends h).norm (e.filter_mono w.approaches)
end Branch
end Oka.Grauert.Normalize
