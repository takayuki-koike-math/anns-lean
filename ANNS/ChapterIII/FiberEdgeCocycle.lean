module

public import ANNS.ChapterIII.FiberEdgeSeries

/-! # ANNS III.2.207–208. Finite coboundaries and the cocycle identity for the limit -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2150000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.FiberExpansion.Sharp

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200
open ANNS.ChapterII OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open Set Function
open scoped Topology
attribute [local instance] OrderedCech.has_ext
open UedaEstimate UedaEstimate.Cech
variable {X : TopCat.{0}} {I J G : Type} [AddCommGroup G]
variable {U : I → Opens X} {V : J → Opens X}
variable {a b : Edges U Torus}
open Laurent ComplexGeometry Filter
variable {A D : Opens ℂ} {W Z : Opens X} {B : Atlas X} {x : X} {w : ℂ}
variable {F G : X → ℂ → ℂ} {n : ℤ}
variable {F₁ F₂ : I → I → X → ℂ → ℂ} {l : I → I → X → ℂ}
variable {b₀ : ℤ → I → X → ℂ}
variable {δ : ℕ → ℝ} {k : ℕ → ℕ} {ρ R S : ℝ} {m : ℕ}
variable {i j : I} {v : ℝ} {t : ℕ → ℝ}

def vertexTerm (a : Edges U Torus) (t : ℕ → ℝ) (i : I) (m : ℕ) (x : X) (w : ℂ) :=
  primitive a m (t m) i x * w ^ m

theorem delta_term (a : Edges U Torus) (t : ℕ → ℝ) (i j : I) (m : ℕ) (x : X) (w : ℂ) :
    vertexTerm a t j m x ((transition a i j x)⁻¹ * w) - vertexTerm a t i m x w =
      edgeTerm a t i j m x w := by
  rw [vertexTerm,vertexTerm,edgeTerm,difference,twist,transition_power,zpow_neg,zpow_natCast,
    mul_pow,inv_pow]
  ring

theorem cocycle_term (ha : Closed a) (t : ℕ → ℝ) (m : ℕ) (i j l : I) (x : X)
    (hi : x ∈ U i) (hj : x ∈ U j) (hl : x ∈ U l) (w : ℂ) :
    edgeTerm a t j l m x ((transition a i j x)⁻¹ * w) - edgeTerm a t i l m x w +
      edgeTerm a t i j m x w = 0 := by
  rw [← delta_term,← delta_term,← delta_term,← mul_assoc,← mul_inv_rev,transition_mul ha i j l x hi hj hl]
  abel

theorem Admissible.cocycle (h : Admissible A t) (r : Radial A)
    (B : Atlas X) (ha : Closed a) : Overlap.Cocycle B a A (series a t) := by
  refine ⟨h.pairwise r B a,?_⟩
  intro i j l x hi hj hl w hw
  have hw' := r.circular (Overlap.inverse_norm a i j x) _ hw
  exact (((h.sum r a hj hl hw').sub (h.sum r a hi hl hw)).add (h.sum r a hi hj hw)).unique
    (hasSum_zero.congr_fun fun m => cocycle_term ha t m i j l x hi hj hl w)

theorem product_sum {f : ℕ → X → ℂ → ℂ} (p : ∀ n, ProductHol B W A (f n)) (L : Finset ℕ) :
    ProductHol B W A (fun x w => ∑ m ∈ L, f m x w) := by
  induction L using Finset.induction_on with
  | empty => simp only [Finset.sum_empty];exact fun _ _ _ => analyticAt_const
  | @insert n L hn ih =>
    simp only [Finset.sum_insert hn]
    exact (p n).add ih

def sectionSum (a : Edges U Torus) (t : ℕ → ℝ) (L : Finset ℕ) (i : I) (x : X) (w : ℂ) :=
  ∑ m ∈ L, vertexTerm a t i m x w

def truncation (a : Edges U Torus) (t : ℕ → ℝ) (L : Finset ℕ)
    (i j : I) (x : X) (w : ℂ) := ∑ m ∈ L, edgeTerm a t i j m x w

theorem section_hol (B : Atlas X) (A : Opens ℂ) (a : Edges U Torus)
    (t : ℕ → ℝ) (L : Finset ℕ) : Overlap.Family B U A (sectionSum a t L) := by
  intro i
  refine product_sum (f := vertexTerm a t i) (fun m => ?_) L
  exact ProductHol.of_fiber B (U i) (g := fun w => (t m:ℂ) * unit a m i / (error a m : ℂ) * w^m)
    (fun _ _ => analyticAt_const.mul (analyticAt_id.pow m))

theorem finite_exact (B : Atlas X) (A : Opens ℂ) (a : Edges U Torus)
    (t : ℕ → ℝ) (L : Finset ℕ) : Overlap.Exact B a A (truncation a t L) := by
  refine ⟨sectionSum a t L,section_hol B A a t L,?_⟩
  intro i j x _ _ w _
  rw [sectionSum,sectionSum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun m _ => delta_term a t i j m x w

theorem finite_hol (B : Atlas X) (A : Opens ℂ) (a : Edges U Torus)
    (t : ℕ → ℝ) (L : Finset ℕ) : Overlap.Pairwise B U A (truncation a t L) :=
  fun i j => product_sum (term_hol B A a t i j) L

end ANNS.ChapterIII.FiberExpansion.Sharp
