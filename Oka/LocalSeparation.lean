module

public import Oka.FiniteFibreShrink
public import Oka.FibreInterpolation
public import Oka.GlobalConstants

/-! Separating points on one common neighbourhood of a finite fibre by holomorphic functions on the whole preimage. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Fibres
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Stein.Thickening AnalyticSheaf Transfer
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y} {U V : Opens Y}
variable {I K : Type}
variable {W Z : Opens X}


def SeparatesOn (A : Functions X) (W : Opens X) :=
  ∀ x y : W, x ≠ y → ∃ s : Coeff A.R W, A.ev x s = 1 ∧ A.ev y s = 0

theorem normalize (a : Atlas A) (s : Coeff A.R W) (x y : W)
    (h : A.ev x s ≠ A.ev y s) :
    ∃ t : Coeff A.R W, A.ev x t = 1 ∧ A.ev y t = 0 := by
  let c := (A.ev x s - A.ev y s)⁻¹
  refine ⟨ρ A.R le_top (a.scalars c) * (s - ρ A.R le_top (a.scalars (A.ev y s))),?_,?_⟩
  · rw [map_mul,map_sub,A.res,A.res,a.ev_scalars,a.ev_scalars]
    exact inv_mul_cancel₀ (sub_ne_zero.mpr h)
  · rw [map_mul,map_sub,A.res,A.res,a.ev_scalars,a.ev_scalars,sub_self,mul_zero]

theorem on_part (a : Atlas A) (h : SteinOpen A W) (i : Z ≤ W) :
    SeparatesOn A Z := by
  intro x y he
  let u (t : Z) : W := ⟨t.val,i t.property⟩
  have hne : u x ≠ u y :=
    fun e => he (Subtype.ext (congrArg (fun t : W => t.val) e))
  obtain ⟨s,hs⟩ := IsStein.separate h (u x) (u y) hne
  let k := i.trans (Open.up_top W)
  apply normalize a (ρ A.R k s)
  rw [A.res,A.res]
  exact hs

theorem SeparatesOn.disjoint {W : Opens X} {D : I → Opens X} (k : ∀ i, D i ≤ W)
    (cov : ∀ x ∈ W, ∃ i, x ∈ D i) (hd : ∀ i j x, x ∈ D i → x ∈ D j → i = j)
    (h : ∀ i, SeparatesOn A (D i)) : SeparatesOn A W := by
  intro x y he
  have loc (i : I) : ∃ s : Coeff A.R (D i),
      (∀ hx : x.val ∈ D i, A.ev ⟨x.val,hx⟩ s = 1) ∧
      (∀ hy : y.val ∈ D i, A.ev ⟨y.val,hy⟩ s = 0) := by
    by_cases hx : x.val ∈ D i
    · by_cases hy : y.val ∈ D i
      · obtain ⟨s,hs,ht⟩ := h i ⟨x.val,hx⟩ ⟨y.val,hy⟩
          (fun e => he (Subtype.ext (congrArg (fun t : D i => t.val) e)))
        exact ⟨s,fun _ => hs,fun _ => ht⟩
      · exact ⟨1,fun _ => map_one _,fun hy' => (hy hy').elim⟩
    exact ⟨0,fun hx' => (hx hx').elim,fun _ => map_zero _⟩
  choose u hu hv using loc
  obtain ⟨s,hs⟩ := Transfer.glue A.unit k cov hd u
  let t : Coeff A.R W := s
  have ht (i : I) : ρ A.R (k i) t = u i := hs i
  obtain ⟨i,hi⟩ := cov x x.property
  obtain ⟨j,hj⟩ := cov y y.property
  refine ⟨t,?_,?_⟩
  · rw [← A.res (k i) ⟨x.val,hi⟩ t,ht,hu]
  · rw [← A.res (k j) ⟨y.val,hj⟩ t,ht,hv]

theorem saturated [T2Space X] (a : Atlas A) (h : IsProperMap f)
    (hp : (Fiber f p).Finite) : ∃ V : Opens Y, p ∈ V ∧ SeparatesOn A (pre f V) := by
  choose W _ hw hs using fun x : Fiber f p => a x.val ⊤ trivial
  obtain ⟨V,_,hv,Z,hz,k,cov,hd⟩ := Relative.separate h (D := ⊤) trivial hp W hw
  exact ⟨V,hv,SeparatesOn.disjoint k cov hd (fun i => on_part a (hs i) (hz i))⟩

theorem along_fibre (h : SeparatesOn A (pre f V)) (hp : p ∈ V) : Separates A f p := by
  intro x y he
  exact ⟨V,hp,h (atFibre hp x) (atFibre hp y)
    (fun e => he (Subtype.ext (congrArg (fun t : pre f V => t.val) e)))⟩

end Oka.Grauert.Fibres
