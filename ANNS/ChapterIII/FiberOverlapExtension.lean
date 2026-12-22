module

public import ANNS.ChapterIII.FiberProductCalculus

/-! # ANNS III.2.206. Propagating normal convergence back to the original covering -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.FiberExpansion.Overlap

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200
open ANNS.ChapterII OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open Set Function
open scoped Topology
attribute [local instance] OrderedCech.has_ext
open UedaEstimate UedaEstimate.Cech
variable {X : TopCat.{0}} {I J G : Type} [AddCommGroup G]
variable {U : I → Opens X} {V : J → Opens X}
variable {a b : Edges U Torus} {f g : I → X → ℂ}
open Laurent ComplexGeometry Filter
variable {A D : Opens ℂ} {W Z : Opens X} {B : Atlas X} {x : X} {w : ℂ}
variable {F G : X → ℂ → ℂ} {s t : I → X → ℂ → ℂ} {n : ℤ}
variable {F₁ F₂ : I → I → X → ℂ → ℂ} {l : I → I → X → ℂ}
variable {b₀ : ℤ → I → X → ℂ}

def SomePatch (B : Atlas X) (U : I → Opens X) (A : Opens ℂ) (b : ℤ → I → X → ℂ) : Prop :=
  ∀ x, ∃ (j : I) (W : Opens X), x ∈ W ∧ W ≤ U j ∧ ∃ g : X → ℂ → ℂ,
    ProductHol B W A g ∧ ∀ y ∈ W, ∀ w ∈ A, HasSum (fun n : ℤ => b n j y * w^n) (g y w)

def summed (b : ℤ → I → X → ℂ) (i : I) (x : X) (w : ℂ) :=
  ∑' n : ℤ, b n i x * w^n

theorem across (hf : Pairwise B U A F₁) (r : Radial A)
    (e : ∀ n, equationAt a n (coefficients A F₁ n) (b₀ n))
    {i j : I} (hi : x ∈ U i) (hj : x ∈ U j) (hw : w ∈ A)
    {c : ℂ} (k : HasSum (fun n : ℤ => b₀ n j x * ((transition a i j x)⁻¹ * w)^n) c) :
    HasSum (fun n : ℤ => b₀ n i x * w^n) (c - F₁ i j x w) := by
  refine (k.sub (r.sum (hf.fiber hi hj) hw)).congr_fun ?_
  intro n
  rw [mul_zpow,inv_power,← show transition a i j x ^ (-n) * b₀ n j x - b₀ n i x =
    expand A (F₁ i j x) n from e n i j x hi hj]
  ring

theorem SomePatch.extend (h : SomePatch B U A b₀) (hf : Pairwise B U A F₁)
    (r : Radial A) (e : ∀ n, equationAt a n (coefficients A F₁ n) (b₀ n))
    (i : I) (x : X) (hi : x ∈ U i) :
    ∃ W : Opens X, x ∈ W ∧ ∃ g : X → ℂ → ℂ, ProductHol B W A g ∧
      ∀ y ∈ W, ∀ w ∈ A, HasSum (fun n : ℤ => b₀ n i y * w^n) (g y w) := by
  obtain ⟨j,W,hx,hw,g,hg,s⟩ := h x
  let V := U i ⊓ W
  have l : V ≤ U i := inf_le_left
  have k : V ≤ U j := inf_le_right.trans hw
  have d := (hg.mono (show V ≤ W from inf_le_right) le_rfl).transition_rotate r a l k
  refine ⟨V,⟨hi,hx⟩,_,d.sub ((hf i j).mono (le_inf l k) le_rfl),?_⟩
  intro y hy w hyw
  exact across hf r e (l hy) (k hy) hyw (s y hy.2 _ (r.circular (inverse_norm a i j y) w hyw))

theorem SomePatch.global (h : SomePatch B U A b₀) (hf : Pairwise B U A F₁)
    (r : Radial A) (e : ∀ n, equationAt a n (coefficients A F₁ n) (b₀ n)) :
    Sums U A b₀ (summed b₀) ∧ Solves B a A F₁ (summed b₀) := by
  have k : Sums U A b₀ (summed b₀) := by
    intro i x hi w hw
    obtain ⟨W,hx,g,_,d⟩ := h.extend hf r e i x hi
    exact (d x hx w hw).summable.hasSum
  refine ⟨k,fun i => ProductHol.of_local ?_,k.solve r hf e⟩
  intro x hi
  obtain ⟨W,hx,g,hg,d⟩ := h.extend hf r e i x hi
  exact ⟨W,hx,g,hg,fun y hy w hw => (d y hy w hw).tsum_eq⟩

theorem SomePatch.shrink (h : SomePatch B U D b₀) (hf : Pairwise B U A F₁)
    (r : Radial A) (p : Radial D) (i : D ≤ A)
    (e : ∀ n, equationAt a n (coefficients A F₁ n) (b₀ n)) :
    Sums U D b₀ (summed b₀) ∧ Solves B a D F₁ (summed b₀) :=
  h.global (hf.restrict i) p (fun n j k x hj hk =>
    (e n j k x hj hk).trans (hf.natural r p i n j k x hj hk).symm)

end ANNS.ChapterIII.FiberExpansion.Overlap
