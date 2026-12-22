module

public import ANNS.ChapterIII.OhsawaCutRestriction

/-! # ANNS III.2.194. Smooth cutoffs across a band of positive curvature. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2290000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Ohsawa

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5500
open ComplexTangent ComplexGeometry Filter Set Function
open scoped Topology ContDiff Manifold ComplexOrder ComplexConjugate
open HolBundle HolBundle.Presentation Bidegree Bidegree.WithFrame
open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped TensorProduct Bundle InnerProductSpace LinearPMap
open Hodge MeasureTheory HodgeVolume GraphCore L2Existence
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {x y : X} {n p q r : ℕ}
open KodairaEmbedding Plurisubharmonic Plurisubharmonic.Strict
variable {b : A.Pure n} {ψ : X → ℝ} {c : ℝ} {K : Set X} {W U : Opens X}
variable {L N R : HolBundle.Object A 1} (F : L.data.Frame U) (G : N.data.Frame U)
variable {s : X → ℝ} {t : ℝ} (d : A.RealCOn ∞ s univ) (z : ∀ x ∉ U, s x = 0) (ht : 0 < t)

def shell (s : X → ℝ) (t : ℝ) (x : X) := Real.smoothTransition ((s x - t) / t)

theorem shell_smooth (t : ℝ) (d : A.RealCOn ∞ s univ) :
    A.RealCOn ∞ (shell s t) univ := by
  intro x _
  exact Real.smoothTransition.contDiffAt.comp _
    ((show ContDiffAt ℝ ∞ (s ∘ (A.chart x).e.symm) ((A.chart x).e x)
      from d x trivial).sub contDiffAt_const |>.div_const t)

omit [TopologicalSpace X] in
include ht in
theorem shell_zero (h : s x ≤ t) : shell s t x = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr h) ht.le)

omit [TopologicalSpace X] in
include ht in
theorem shell_one (h : 2*t ≤ s x) : shell s t x = 1 :=
  Real.smoothTransition.one_of_one_le ((le_div_iff₀ ht).mpr (by linarith))

include d z ht in
theorem shell_near : ∀ x ∉ U, ∀ᶠ y in 𝓝 x, shell s t y = 0 := by
  intro x hx
  filter_upwards [(d x trivial).continuousAt.eventually
    (gt_mem_nhds ((z x hx).trans_lt ht))] with y hy
  exact shell_zero ht (le_of_lt hy)

def truncate (v : L.data.Form U p q) : L.data.Form ⊤ p q :=
  cut (shell_smooth t d) (shell_near d z ht) v

theorem truncate_one (v : L.data.Form U p q) (l : W ≤ U) (e : ∀ x ∈ W, 2*t ≤ s x) :
    onOpen W (truncate d z ht v) = L.data.restrictForm p q l v :=
  cut_one _ _ v l fun x hx => shell_one ht (e x hx)

theorem truncate_zero (v : L.data.Form U p q) (e : ∀ x ∈ W, s x ≤ t) :
    onOpen W (truncate d z ht v) = 0 :=
  cut_zero _ _ v fun x hx => shell_zero ht (e x hx)

theorem truncate_convert (v : L.data.Form U p q) :
    onOpen U (truncate d z ht (convertForm F G v)) =
      convertForm F G (onOpen U (truncate d z ht v)) :=
  cut_convert F G _ _ v

theorem truncate_dbar (v : L.data.Form U p q) :
    onOpen U (N.data.dbar ⊤ p q (truncate d z ht (convertForm F G v))) =
      convertForm F G (onOpen U (L.data.dbar ⊤ p q (truncate d z ht v))) :=
  cut_dbar F G _ _ v

end ANNS.ChapterIII.Ohsawa

