module

public import Oka.NormalizeSeparation

/-! Interpolation of arbitrary scalar values on any finite set of branches above one point. -/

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
variable {z w : Branch A}
variable {J : Type} [Fintype J] {G : I → X → ℂ}

variable (a : Atlas A) (c : J → Branch A)
variable (h : ∀ i, (c i).base = p) (k : Function.Injective c)
include a h k

theorem interpolate_one (i : J) :
    ∃ f, Weak A p f ∧ (c i).val f = 1 ∧ ∀ j, j ≠ i → (c j).val f = 0 := by
  have t (j : J) : ∃ f, Weak A p f ∧ (c i).val f = 1 ∧ (j ≠ i → (c j).val f = 0) := by
    by_cases e : j = i
    · exact ⟨1,hol_one.weak,(c i).eval_hol hol_one,fun b => (b e).elim⟩
    obtain ⟨f,hf,s,r⟩ := distinguish a (h i) (h j) (k.ne (Ne.symm e))
    exact ⟨f,hf,s,fun _ => r⟩
  choose F hf e d using t
  refine ⟨_,weak_prod Finset.univ F (fun j _ => hf j),?_,fun j hj => ?_⟩
  · rw [(c i).eval_prod Finset.univ F (fun j _ => by rw [h]; exact hf j)]
    exact Finset.prod_eq_one fun j _ => e j
  · rw [(c j).eval_prod Finset.univ F (fun i _ => by rw [h]; exact hf i)]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (d j hj)

theorem interpolate (b : J → ℂ) : ∃ f, Weak A p f ∧ ∀ i, (c i).val f = b i := by
  choose F hf e d using interpolate_one a c h k
  let G (j : J) := (fun _ : X => b j) * F j
  have hh (j : J) : Weak A p (G j) := (hol_const a (b j)).weak.mul (hf j)
  refine ⟨_,weak_sum Finset.univ G (fun i _ => hh i),fun i => ?_⟩
  rw [(c i).eval_sum Finset.univ G (fun j _ => by rw [h]; exact hh j)]
  have t (j : J) : (c i).val (G j) = b j * (c i).val (F j) := by
    unfold G
    rw [(c i).eval_mul (hol_const a _).weak (by rw [h]; exact hf j),
      (c i).eval_hol (hol_const a _)]
  rw [Finset.sum_eq_single i,t,e,mul_one]
  · intro j _ hj
    rw [t,d j i hj.symm,mul_zero]
  · exact fun hi => (hi (Finset.mem_univ _)).elim
end Oka.Grauert.Normalize
