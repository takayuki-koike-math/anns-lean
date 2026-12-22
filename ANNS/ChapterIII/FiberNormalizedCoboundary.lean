module

public import ANNS.ChapterIII.FiberUnitCochain

/-! # ANNS III.2.207–208. The normalized coboundary in (244) has norm one and a unique holomorphic primitive -/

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

theorem difference_scale (a : Edges U Torus) (m : ℕ) (v : ℝ) (i j : I) (x : X) :
    difference a m v i j x = (v:ℂ) * difference a m 1 i j x := by
  rw [difference_formula,difference_formula,Complex.ofReal_one,one_mul,mul_div_assoc]

def edgeNorm (U : I → Opens X) (l : I → I → X → ℂ) :=
  supNorm (doubles U) (fun p => l p.1 p.2)

theorem norm_one (e : 0 < error a m) : edgeNorm U (difference a m 1) = 1 := by
  let s := fun p : I × I => difference a m 1 p.1 p.2
  have d : ∀ p x, x ∈ doubles U p → ‖s p x‖ ≤ 1 := by
    intro p x hx
    exact (difference_bound a m 1 hx.1 hx.2).trans_eq (abs_one)
  have l := bounded_sizes zero_le_one d
  refine (sup_le_bound zero_le_one d).antisymm ?_
  apply le_of_mul_le_mul_right _ e
  rw [one_mul]
  refine distance_le ⟨mul_nonneg (norm_nonneg' l) e.le,unit a m,norm_unit a m,?_⟩
  intro i j x hi hj
  have k := norm_le_sup l (j := (i,j)) (x := x) ⟨hi,hj⟩
  change ‖difference a m 1 i j x‖ ≤ _ at k
  rw [difference_formula,Complex.ofReal_one,one_mul,norm_div,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos e] at k
  exact (div_le_iff₀ e).mp k

theorem formula_244 (hu : iSup U = ⊤) (ha : Closed a)
    (hn : ¬ IsOfFinAddOrder (classOf hu a ha)) (hm : 0 < m) :
    0 < error a m ∧ edgeNorm U (difference a m 1) = 1 ∧
    Overlap.equationAt a m (difference a m 1) (primitive a m 1) ∧
    ∀ i x, ‖primitive a m 1 i x‖ = (error a m)⁻¹ := by
  have e := (errors hu ha hn).pos m hm
  exact ⟨e,norm_one e,equation _ _ _,fun i x => by rw [primitive_norm,abs_one,one_div]⟩

theorem unique [CompactSpace X] [ConnectedSpace X] (hu : iSup U = ⊤) (ha : Closed a)
    (hn : ¬ IsOfFinAddOrder (classOf hu a ha)) (hm : 0 < m)
    {f : I → X → ℂ} (hf : Hol B U f) (h : Overlap.equationAt a m (difference a m v) f) :
    ∀ i x, x ∈ U i → f i x = primitive a m v i x := by
  refine primitive_unique hu (twisted ha m) ?_ hf (primitive_hol B a m v) ?_
  · rw [show classOf hu _ (twisted ha m) = _ from class_power hu ha (-(m:ℤ)),
      neg_smul,neg_ne_zero]
    exact nonzero hn hm
  intro i j x hi hj
  exact (show transition (twist a m) i j x * f j x - f i x = difference a m v i j x by
    rw [twist,transition_power]
    exact h i j x hi hj)

end ANNS.ChapterIII.FiberExpansion.Sharp
