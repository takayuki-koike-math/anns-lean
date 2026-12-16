module

public import Oka.ProductEqualizer
public import Oka.FibrePairGenerators

/-! Local lifts of quotient sections turn the finite test on a pair of points into equations on the product. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FibrePairs
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Cartan Remmert Fibres
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {g : Map A B f}
variable {Z E : Set X} {p : Y} {x y : X} {U W : Opens X} {V D : Opens Y}
variable {I : Type} [Fintype I]


open Cartesian

theorem lifts (s : I → Sec (QuotientSheaf A Z) U) (hx : x ∈ U) :
    ∃ (W : Opens X) (i : W ≤ U) (_ : x ∈ W) (t : I → Coeff A.R W),
      ∀ y : W, ∀ hy : y.val ∈ Z, ∀ k, value ⟨y.val,i y.property⟩ hy (s k) = A.ev y (t k) := by
  choose D j hd t ht using fun k =>
    epi_lifts (quotientMap A Z) inferInstance U (s k) x hx
  obtain ⟨W,i,hw,e⟩ := Thickening.refine_all hx hd
  refine ⟨W,i,hw,fun k => ρ A.R (e k) (t k),fun y hy k => ?_⟩
  rw [A.res]
  exact value_of_lift ⟨y.val,i y.property⟩ hy (s k) (j k) (e k y.property) (t k) (ht k)

theorem analytic_same [T2Space Y] (a : Atlas A) (b : Atlas B)
    (g : Map A B f) (hz : AnalyticSubset A Z) :
    AnalyticSubset (product a a) (same f Z) :=
  analytic_inter (analytic_inter (analytic_preimage (fstMap a a) hz)
    (analytic_preimage (sndMap a a) hz))
    (Cartesian.equalizer ((fstMap a a).comp g) ((sndMap a a).comp g) b)

theorem equations (a : Atlas A) (g : Map A B f)
    (ht : (push g.ringMap (QuotientSheaf A Z)).IsFiniteType) (z : X × X)
    (he : f z.1 = f z.2) :
    ∃ E : Set (X × X), EquationsAt (product a a) E z ∧
      ∀ᶠ w in 𝓝 z, w ∈ same f Z → (w ∈ E ↔ Agree A f Z w.1 w.2) := by
  obtain ⟨V,hv,I,fi,s,hs⟩ := finite_test g ht (f z.1)
  obtain ⟨U,i,hu,t,et⟩ := lifts s (show z.1 ∈ pre f V from hv)
  obtain ⟨W,j,hw,u,eu⟩ := lifts s (show z.2 ∈ pre f V from (show f z.2 ∈ V by rwa [← he]))
  let l : box U W ≤ pre (left X X) U := fun _ h => h.1
  let r : box U W ≤ pre (right X X) W := fun _ h => h.2
  let C := product a a
  let q (k : I) := ρ C.R l (pull (fstMap a a).ringMap U (t k)) -
    ρ C.R r (pull (sndMap a a).ringMap W (u k))
  let E := {w | ∃ h : w ∈ box U W, ∀ k, C.ev ⟨w,h⟩ (q k) = 0}
  have h : z ∈ box U W := ⟨hu,hw⟩
  refine ⟨E,⟨box U W,h,I,fi,q,fun y => ⟨fun ⟨_,e⟩ => e,fun e => ⟨y.property,e⟩⟩⟩,?_⟩
  filter_upwards [(box U W).isOpen.mem_nhds h] with w hw H
  let x : U := ⟨w.1,hw.1⟩
  let y : W := ⟨w.2,hw.2⟩
  have e (k : I) : C.ev ⟨w,hw⟩ (q k) = A.ev x (t k) - A.ev y (u k) := by
    unfold q C
    rw [map_sub,(product a a).res,(product a a).res,(fstMap a a).ev,(sndMap a a).ev]
    rfl
  rw [hs ⟨_,i hw.1⟩ ⟨_,j hw.2⟩ H.1.1 H.1.2 H.2]
  have eq (k : I) := (e k).trans
    (congrArg₂ (· - ·) (et x H.1.1 k).symm (eu y H.1.2 k).symm)
  exact ⟨fun ⟨_,h⟩ k => sub_eq_zero.mp ((eq k).symm.trans (h k)),
    fun h => ⟨hw,fun k => (eq k).trans (sub_eq_zero.mpr (h k))⟩⟩
end Oka.Grauert.FibrePairs
