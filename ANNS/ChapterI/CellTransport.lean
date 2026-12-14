module

public import ANNS.ChapterI.FundamentalGroups
public import Mathlib.Topology.Subpath
public import Mathlib.Tactic.Group

/-! # Transport on a patch and the boundary of a square
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open Set Function Topology unitInterval
open scoped Classical

namespace ANNS.AlgebraicTopology.Cell


variable {X Y G : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Group G]
    {U V : Set X} {w v : (I → X) → G} {p : I → X} {a b c : I}

abbrev seg (p : I → X) (a b : I) : I → X := p ∘ Icc.convexComb a b

omit [TopologicalSpace X] in
@[simp] theorem seg_zero (p : I → X) (a b : I) : seg p a b 0 = p a := by simp [seg]
omit [TopologicalSpace X] in
@[simp] theorem seg_one (p : I → X) (a b : I) : seg p a b 1 = p b := by simp [seg]
omit [TopologicalSpace X] in
@[simp] theorem seg_full (p : I → X) : seg p 0 1 = p := by ext; simp [seg]
omit [TopologicalSpace X] in
@[simp] theorem seg_id (p : I → X) (a : I) : seg p a a = fun _ ↦ p a := by ext; simp [seg]

theorem continuous_seg (hp : Continuous p) (a b : I) : Continuous (seg p a b) :=
  hp.comp (Icc.continuous_convexComb _ _)

theorem seg_mem (h : a ≤ b) (t : I) : Icc.convexComb a b t ∈ Icc a b :=
  ⟨Icc.le_convexComb h _,Icc.convexComb_le h _⟩

theorem seg_mono (h : a ≤ b) : Monotone (Icc.convexComb a b) := by
  intro x y hxy
  rw [← Subtype.coe_le_coe] at h hxy ⊢
  simp only [Icc.coe_convexComb]
  nlinarith

omit [TopologicalSpace X] in
theorem seg_seg (p : I → X) (a b s t : I) :
    seg (seg p a b) s t = seg p (Icc.convexComb a b s) (Icc.convexComb a b t) := by
  funext u
  apply congrArg p
  apply Subtype.ext
  simp only [Icc.coe_convexComb]
  ring

/-- A transport is evaluated in traversal order. It is defined only up
to its values on paths contained in U. The square identity encodes both
homotopy invariance and concatenation, without endpoint casts. -/
structure FlatOn (U : Set X) (w : (I → X) → G) : Prop where
  const : ∀ x ∈ U, w (fun _ ↦ x) = 1
  square : ∀ F : I × I → X,Continuous F → (∀ z,F z ∈ U) →
    w (fun t ↦ F (t,0)) * w (fun t ↦ F (1,t)) =
    w (fun t ↦ F (0,t)) * w (fun t ↦ F (t,1))

theorem FlatOn.cut (hw : FlatOn U w) (hp : Continuous p) (hu : ∀ t,p t ∈ U)
    (a b c : I) : w (seg p a b) * w (seg p b c) = w (seg p a c) := by
  have hh := hw.square (fun z ↦ p (Icc.convexComb a (Icc.convexComb b c z.2) z.1))
    (hp.comp (by unfold Icc.convexComb; fun_prop)) (fun _ ↦ hu _)
  simpa only [Icc.convexComb_zero,Icc.convexComb_one,hw.const _ (hu a),one_mul,seg,
    Function.comp_def] using hh

theorem FlatOn.part (hw : FlatOn U w) (hp : Continuous p)
    (hu : MapsTo p (Icc a c) U) (hab : a ≤ b) (hbc : b ≤ c) :
    w (seg p a b) * w (seg p b c) = w (seg p a c) := by
  obtain ⟨s,hs⟩ := (show b ∈ range (Icc.convexComb a c) by
    rw [Path.range_subpathAux,uIcc_of_le (hab.trans hbc)]
    exact ⟨hab,hbc⟩)
  have h := hw.cut (continuous_seg hp a c)
    (fun t ↦ hu (seg_mem (hab.trans hbc) t)) 0 s 1
  simpa only [seg_seg,Icc.convexComb_zero,Icc.convexComb_one,hs] using h

theorem FlatOn.pull (hw : FlatOn V w) {S : Set Y} {f : Y → X}
    (hf : ContinuousOn f S) (hm : MapsTo f S V) :
    FlatOn S (fun q ↦ w (f ∘ q)) := by
  refine ⟨fun x h ↦ hw.const _ (hm h),fun F hF h ↦ ?_⟩
  exact hw.square (f ∘ F) (hf.comp_continuous hF h) (fun z ↦ hm (h z))

theorem FlatOn.twist (hw : FlatOn U w) (D : X → G) :
    FlatOn U (fun q ↦ D (q 0) * w q * (D (q 1))⁻¹) := by
  constructor
  · intro x hx
    simp [hw.const x hx]
  · intro F hF h
    simp only [mul_assoc,inv_mul_cancel_left]
    simp only [← mul_assoc]
    rw [mul_assoc (D _) (w _) (w _),hw.square F hF h]
    group

end ANNS.AlgebraicTopology.Cell
