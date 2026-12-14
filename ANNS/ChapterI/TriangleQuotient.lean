module

public import ANNS.ChapterI.SingularPaths
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex

/-! # A triangle as a quotient of the square

The square map (s,t) ↦ ((1-t)(1-s),(1-t)s,t) collapses exactly its top
edge. Compactness proves it is a quotient map. Thus a continuous map
constant along that edge descends continuously, including at the vertex.
This supplies the continuity step in ANNS I.7.12.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology Convexity

namespace ANNS.Triangle

abbrev Simplex := StdSimplex ℝ (Fin 3)

/-- Collapse the top edge of the square onto the last vertex. -/
def squareToTriangle (p : unitInterval × unitInterval) : Simplex where
  weights := Finsupp.equivFunOnFinite.symm
    ![(1 - (p.2 : ℝ)) * (1 - (p.1 : ℝ)), (1 - (p.2 : ℝ)) * (p.1 : ℝ), (p.2 : ℝ)]
  nonneg i := by
    have hs0 := p.1.property.1
    have hs1 := p.1.property.2
    have ht0 := p.2.property.1
    have ht1 := p.2.property.2
    fin_cases i
    · change 0 ≤ (1 - (p.2 : ℝ)) * (1 - (p.1 : ℝ))
      exact mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr hs1)
    · change 0 ≤ (1 - (p.2 : ℝ)) * (p.1 : ℝ)
      exact mul_nonneg (sub_nonneg.mpr ht1) hs0
    · exact ht0
  total := by
    simp [Finsupp.sum_fintype, Fin.sum_univ_succ]
    ring

@[simp] theorem weight_zero (s t : unitInterval) :
    (squareToTriangle (s,t)).weights 0 = (1 - (t : ℝ)) * (1 - (s : ℝ)) := rfl

@[simp] theorem weight_one (s t : unitInterval) :
    (squareToTriangle (s,t)).weights 1 = (1 - (t : ℝ)) * (s : ℝ) := rfl

@[simp] theorem weight_two (s t : unitInterval) :
    (squareToTriangle (s,t)).weights 2 = (t : ℝ) := rfl

theorem continuous_squareToTriangle : Continuous squareToTriangle := by
  rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin 3)).continuous_iff]
  apply continuous_pi
  intro i
  fin_cases i <;> change Continuous (fun p : unitInterval × unitInterval ↦ _)
  all_goals dsimp [squareToTriangle]; fun_prop

theorem squareToTriangle_surjective : Surjective squareToTriangle := by
  intro z
  have hsum : z.weights 0 + z.weights 1 + z.weights 2 = 1 := by
    simpa only [Fin.sum_univ_three] using z.total_of_fintype
  have h0 := z.weights_nonneg 0
  have h1 := z.weights_nonneg 1
  have h2 := z.weights_nonneg 2
  let t : unitInterval := ⟨z.weights 2, h2, by linarith⟩
  by_cases ht : z.weights 2 = 1
  · have hz0 : z.weights 0 = 0 := by linarith
    have hz1 : z.weights 1 = 0 := by linarith
    refine ⟨(0, t), ?_⟩
    ext i
    fin_cases i <;> simp [t, ht, hz0, hz1]
  · have hle : z.weights 2 ≤ 1 := by linarith
    have hpos : 0 < 1 - z.weights 2 := sub_pos.mpr (lt_of_le_of_ne hle ht)
    let s : unitInterval := ⟨z.weights 1 / (1 - z.weights 2),
      div_nonneg h1 hpos.le, (div_le_one hpos).mpr (by linarith)⟩
    refine ⟨(s, t), ?_⟩
    ext i
    fin_cases i
    · change (1 - z.weights 2) * (1 - z.weights 1 / (1 - z.weights 2)) = z.weights 0
      field_simp
      nlinarith
    · change (1 - z.weights 2) * (z.weights 1 / (1 - z.weights 2)) = z.weights 1
      exact mul_div_cancel₀ _ hpos.ne'
    · rfl

theorem squareToTriangle_fibers {p q : unitInterval × unitInterval}
    (h : squareToTriangle p = squareToTriangle q) : p.2 = q.2 ∧ (p.1 = q.1 ∨ p.2 = 1) := by
  have ht := congrArg (fun z : Simplex ↦ z.weights 2) h
  have hs := congrArg (fun z : Simplex ↦ z.weights 1) h
  have ht' : p.2 = q.2 := Subtype.ext ht
  refine ⟨ht', ?_⟩
  by_cases hp : p.2 = 1
  · exact Or.inr hp
  · left
    apply Subtype.ext
    change (1 - (p.2 : ℝ)) * (p.1 : ℝ) = (1 - (q.2 : ℝ)) * (q.1 : ℝ) at hs
    rw [← ht'] at hs
    exact mul_left_cancel₀ (sub_ne_zero.mpr (fun he ↦ hp (Subtype.ext he.symm))) hs

/-- Compactness handles the continuity at the collapsed top edge. -/
theorem squareToTriangle_isQuotientMap : IsQuotientMap squareToTriangle := by
  let : T2Space Simplex := (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin 3)).t2Space
  exact .of_surjective_continuous squareToTriangle_surjective continuous_squareToTriangle

def squareMap : C(unitInterval × unitInterval, Simplex) :=
  ⟨squareToTriangle, continuous_squareToTriangle⟩

variable {X : Type*} [TopologicalSpace X]

theorem factorsThrough_of_top_constant (H : C(unitInterval × unitInterval, X))
    (a : X) (h : ∀ s : unitInterval, H (s,1) = a) : FactorsThrough H squareToTriangle := by
  intro p q he
  obtain ⟨ht, hs | hs⟩ := squareToTriangle_fibers he
  · exact congrArg H (Prod.ext hs ht)
  · have hq : q.2 = 1 := ht.symm.trans hs
    rw [show p = (p.1, 1) from Prod.ext rfl hs,
      show q = (q.1, 1) from Prod.ext rfl hq, h, h]

/-- Continuous descent to the triangle; no separation assumption on X is needed. -/
def descend (H : C(unitInterval × unitInterval, X)) (a : X)
    (h : ∀ s : unitInterval, H (s,1) = a) : C(Simplex, X) :=
  squareToTriangle_isQuotientMap.lift (f := squareMap) H (factorsThrough_of_top_constant H a h)

@[simp] theorem descend_square (H : C(unitInterval × unitInterval, X)) (a : X)
    (h : ∀ s : unitInterval, H (s,1) = a) (p : unitInterval × unitInterval) :
    descend H a h (squareToTriangle p) = H p :=
  congrArg (fun f : C(unitInterval × unitInterval, X) ↦ f p)
    (squareToTriangle_isQuotientMap.lift_comp (f := squareMap) H (factorsThrough_of_top_constant H a h))

end ANNS.Triangle
