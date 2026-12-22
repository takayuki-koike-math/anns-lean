module

public import ANNS.ChapterIII.FiberOverlapExtraction

/-! # ANNS III.2.206. Summing all the Cech equations recovers a primitive; changing representatives -/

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

variable {b₀ : ℤ → I → X → ℂ} {R : ℝ}

def Sums (U : I → Opens X) (A : Opens ℂ) (b : ℤ → I → X → ℂ) (s : I → X → ℂ → ℂ) : Prop :=
  ∀ i x, x ∈ U i → ∀ w ∈ A, HasSum (fun n : ℤ => b n i x * w^n) (s i x w)

theorem Family.sums (h : Family B U A s) (r : Radial A) : Sums U A (terms A s) s :=
  fun i _ hi _ hw => r.sum ((h i).fiber hi) hw

theorem Sums.recover (d : Sums U A b₀ s) (r : Radial A) (n : ℤ) (i : I)
    (x : X) (hi : x ∈ U i) : terms A s n i x = b₀ n i x := by
  have e : SeriesOn (baseRadius A) (s i x) (fun n => b₀ n i x) :=
    fun w hw => d i x hi w (r.circle r.base hw)
  exact e.recover r.base.1 n

theorem Sums.delta (d : Sums U A b₀ s) (r : Radial A) (a : Edges U Torus)
    (i j : I) (x : X) (hi : x ∈ U i) (hj : x ∈ U j) (w : ℂ) (hw : w ∈ A) :
    HasSum (fun n : ℤ => (transition a i j x ^ (-n) * b₀ n j x - b₀ n i x) * w^n)
      (s j x ((transition a i j x)⁻¹ * w) - s i x w) := by
  have hz := r.circular (inverse_norm a i j x) w hw
  refine ((d j x hj _ hz).sub (d i x hi w hw)).congr_fun ?_
  intro n
  rw [mul_zpow,inv_power,sub_mul]
  ring

theorem Sums.solve (d : Sums U A b₀ s) (r : Radial A) (hf : Pairwise B U A F₁)
    (e : ∀ n, equationAt a n (coefficients A F₁ n) (b₀ n)) :
    equation a A F₁ s := by
  intro i j x hi hj w hw
  exact (d.delta r a i j x hi hj w hw).unique
    ((r.sum (hf.fiber hi hj) hw).congr_fun fun n => congrArg (· * w^n) (e n i j x hi hj))

theorem equation_iff (r : Radial A) (hf : Pairwise B U A F₁) (hs : Family B U A s) :
    equation a A F₁ s ↔ ∀ n : ℤ, equationAt a n (coefficients A F₁ n) (terms A s n) :=
  ⟨fun e => Solves.coefficient ⟨hs,e⟩ r,fun e => (hs.sums r).solve r hf e⟩

theorem Pairwise.change (h : Pairwise B U A F₁) (k : Pairwise B U A F₂)
    (r : Radial A) (hs : Family B U A s)
    (e : equation a A (fun i j x w => F₁ i j x w - F₂ i j x w) s)
    (n : ℤ) : equationAt a n
      (fun i j x => coefficients A F₁ n i j x - coefficients A F₂ n i j x) (terms A s n) := by
  intro i j x hi hj
  have t := Solves.coefficient ⟨hs,e⟩ r n i j x hi hj
  exact t.trans (((r.series (h.fiber hi hj) r.base).sub
    (r.series (k.fiber hi hj) r.base)).recover r.base.1 n)

end ANNS.ChapterIII.FiberExpansion.Overlap

