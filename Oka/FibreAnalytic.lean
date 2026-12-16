module

public import Oka.SupportReduction
public import Oka.DiscreteAnalytic

/-! Intersections and inverse images of analytic subsets, including the fibre on a coherent support. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y} {V W U : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g)
variable {M N : SheafOfModules.{0} R} {L : SheafOfModules.{0} S}

variable {Z E : Set X} {U' W' : Opens X}



theorem EquationsAt.inter {x : X} (h : EquationsAt A E x) (k : EquationsAt A Z x) :
    EquationsAt A (E ∩ Z) x := by
  obtain ⟨U,hp,I,fi,s,hs⟩ := h
  obtain ⟨V,hq,J,fj,t,ht⟩ := k
  let i : U ⊓ V ≤ U := inf_le_left
  let j : U ⊓ V ≤ V := inf_le_right
  refine ⟨U ⊓ V,⟨hp,hq⟩,I ⊕ J,inferInstance,
    Sum.elim (fun a => ρ A.R i (s a)) (fun b => ρ A.R j (t b)),?_⟩
  intro y
  rw [mem_inter_iff,hs ⟨y.val,i y.property⟩,ht ⟨y.val,j y.property⟩]
  simp only [Sum.forall,Sum.elim_inl,Sum.elim_inr,A.res]

theorem analytic_inter (h : AnalyticSubset A E) (k : AnalyticSubset A Z) :
    AnalyticSubset A (E ∩ Z) :=
  analytic_iff_equations.mpr fun x =>
    (analytic_iff_equations.mp h x).inter (analytic_iff_equations.mp k x)

theorem analytic_preimage (g : Map A B f) {F : Set Y} (h : AnalyticSubset B F) :
    AnalyticSubset A (f ⁻¹' F) := by
  intro x
  obtain ⟨V,hv,n,s,hs⟩ := h (f x)
  refine ⟨pre f V,hv,n,fun i => pull g.ringMap V (s i),fun z => ?_⟩
  simp only [g.ev]
  exact hs ⟨f z,z.property⟩

theorem analytic_fibre [T1Space Y] (g : Map A B f) (b : Atlas B) (p : Y) :
    AnalyticSubset A (Fiber f p) :=
  analytic_preimage g (b.analytic_finite (finite_singleton p))

theorem analytic_fibre_support [T1Space Y] (g : Map A B f) (T : Thickening R A)
    (a : Atlas A) (b : Atlas B) (hM : Coherent R M) (p : Y) :
    AnalyticSubset A (moduleSupport M ∩ Fiber f p) :=
  analytic_inter (support_analytic_thickening T a hM) (analytic_fibre g b p)
end Oka.Grauert
