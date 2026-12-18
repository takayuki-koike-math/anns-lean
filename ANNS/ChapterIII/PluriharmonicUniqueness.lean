module

public import ANNS.ChapterIII.AtlasPluriharmonicSplit
public import ANNS.ChapterIII.PureImaginaryDerivative

/-! # ANNS III.2.77. Uniqueness up to an imaginary constant, and the kernel needed for the sheaf sequence. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}
namespace Atlas

open ANNS.ChapterIII.Pluriharmonic
open scoped ComplexConjugate

variable {A : Atlas X} {B : Atlas Y} {F : X → Y} {a : Chart X} {b : Chart Y}
  {x : X} {f g : X → ℂ} {h : Y → ℂ} {U V : Set X}

open Metric

theorem Good.subtract (hf : A.Good f x) (hg : A.Good g x) : A.Good (f-g) x :=
  AnalyticAt.sub hf hg

theorem Good.negative (hf : A.Good f x) : A.Good (-f) x := AnalyticAt.neg hf

theorem Good.constant_near (hf : A.Good f x) (hk : A.AntiholomorphicAt f x) :
    ∀ᶠ y in 𝓝 x, f y = f x := by
  let a := A.chart x
  have h := locally_constant (f := f ∘ a.e.symm) (x := a.e x) hf hk
  filter_upwards [(a.e.continuousAt (A.mem x)).eventually h,a.e.eventually_left_inverse (A.mem x)]
    with y hy he
  simpa only [Function.comp_apply,he,a.e.left_inv (show x ∈ a.e.source from A.mem x)] using hy

theorem Good.real_unique_near (hf : A.Good f x) (hg : A.Good g x)
    (he : ∀ᶠ y in 𝓝 x, (f y).re = (g y).re) :
    ∀ᶠ y in 𝓝 x, f y - g y = f x - g x := by
  have hh := hf.subtract hg
  apply hh.constant_near
  apply hh.negative.congr
  filter_upwards [he] with y hy
  exact (imaginary_conj (z := f y - g y) (by rw [Complex.sub_re,hy,sub_self])).symm

theorem locally_constant_on (hc : IsPreconnected U)
    (hf : ∀ y ∈ U, ∀ᶠ z in 𝓝 y, f z = f y) {p q : X} (hp : p ∈ U) (hq : q ∈ U) :
    f p = f q := by
  have := isPreconnected_iff_preconnectedSpace.mp hc
  have hh : IsLocallyConstant (fun z : U ↦ f z.val) :=
    (IsLocallyConstant.iff_eventually_eq _).mpr fun z ↦
      continuous_subtypeVal.continuousAt.eventually (hf z.val z.property)
  exact hh.apply_eq_of_preconnectedSpace ⟨p,hp⟩ ⟨q,hq⟩

theorem imaginary_unique (ho : IsOpen U) (hc : _root_.IsConnected U)
    (hf : ∀ z ∈ U, A.Good f z) (hg : ∀ z ∈ U, A.Good g z)
    (he : ∀ z ∈ U, (f z).re = (g z).re) :
    ∃! c : ℝ, ∀ z ∈ U, f z = g z + (c : ℂ) * Complex.I := by
  obtain ⟨p,hp⟩ := hc.nonempty
  have h (x : X) (hx : x ∈ U) : f x - g x = f p - g p :=
    locally_constant_on (f := f-g) hc.isPreconnected
      (fun z hz ↦ (hf z hz).real_unique_near (hg z hz)
        (Filter.eventually_of_mem (ho.mem_nhds hz) he)) hx hp
  refine ⟨(f p - g p).im,fun z hz ↦ ?_,fun c hc ↦ ?_⟩
  · rw [add_comm,← sub_eq_iff_eq_add,h z hz]
    have t := Complex.re_add_im (f p - g p)
    rw [Complex.sub_re,he p hp,sub_self,Complex.ofReal_zero,zero_add] at t
    exact t.symm
  rw [hc p hp,add_sub_cancel_left]
  simp

end Atlas

end ANNS.ChapterIII.ComplexGeometry
