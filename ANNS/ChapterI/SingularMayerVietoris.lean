module

public import ANNS.ChapterI.SingularChainCoefficients

/-! # The chain-level counterexample in ANNS I.7.10

For U = (-∞,3) and V = (1,∞), the coefficient of the simplex t ↦ 4t
vanishes on both pushforward chain groups. It is 1 on that simplex itself.
Thus the difference map on actual integral singular chains is not surjective.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory Limits Set Function
open scoped Simplicial

namespace ANNS.AlgebraicTopology.MayerVietorisCounterexample

abbrev coefficients := ModuleCat.of ℤ ℤ
abbrev chains (X : TopCat) := ((TopCat.toSSet.obj X).chainComplex coefficients).X 1

def leftInclusion : TopCat.of (Iio (3 : ℝ)) ⟶ TopCat.of ℝ :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩

def rightInclusion : TopCat.of (Ioi (1 : ℝ)) ⟶ TopCat.of ℝ :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩

/-- The open sets in the source really cover the real line. -/
theorem open_cover : IsOpen (Iio (3 : ℝ)) ∧ IsOpen (Ioi (1 : ℝ)) ∧
    Iio (3 : ℝ) ∪ Ioi 1 = univ := by
  refine ⟨isOpen_Iio, isOpen_Ioi, ?_⟩
  ext x
  simp only [mem_union, mem_Iio, mem_Ioi, mem_univ, iff_true]
  by_cases h : x < 3
  · exact Or.inl h
  · exact Or.inr (by linarith)

def crossingPath : Path (0 : ℝ) 4 where
  toFun t := 4 * (t : ℝ)
  continuous_toFun := by fun_prop
  source' := by norm_num
  target' := by norm_num

def crossingSimplex : (TopCat.toSSet.obj (TopCat.of ℝ)) _⦋1⦌ :=
  TopCat.toSSetObj₁Equiv.symm ((TopCat.pathEquiv (X := TopCat.of ℝ)).symm crossingPath).hom

/-- Naturality of the interval representation of a singular one-simplex. -/
theorem oneSimplex_map_apply {X Y : TopCat} (f : X ⟶ Y)
    (τ : (TopCat.toSSet.obj X) _⦋1⦌) (t : TopCat.I) :
    TopCat.toSSetObj₁Equiv ((TopCat.toSSet.map f).app _ τ) t =
      f (TopCat.toSSetObj₁Equiv τ t) := rfl

theorem crossing_not_from_left (τ : (TopCat.toSSet.obj (TopCat.of (Iio (3 : ℝ)))) _⦋1⦌) :
    (TopCat.toSSet.map leftInclusion).app _ τ ≠ crossingSimplex := by
  intro h
  have he := congrArg (fun σ ↦ TopCat.toSSetObj₁Equiv σ (1 : TopCat.I)) h
  rw [oneSimplex_map_apply] at he
  have hi := (TopCat.toSSetObj₁Equiv τ (1 : TopCat.I)).property
  change (TopCat.toSSetObj₁Equiv τ 1).val < 3 at hi
  change (TopCat.toSSetObj₁Equiv τ 1).val = _ at he
  simp [crossingSimplex, TopCat.pathEquiv, TopCat.I.homeomorph, crossingPath] at he
  change (TopCat.toSSetObj₁Equiv τ 1).val = 4 * (1 : ℝ) at he
  linarith

theorem crossing_not_from_right (τ : (TopCat.toSSet.obj (TopCat.of (Ioi (1 : ℝ)))) _⦋1⦌) :
    (TopCat.toSSet.map rightInclusion).app _ τ ≠ crossingSimplex := by
  intro h
  have he := congrArg (fun σ ↦ TopCat.toSSetObj₁Equiv σ (0 : TopCat.I)) h
  rw [oneSimplex_map_apply] at he
  have hi := (TopCat.toSSetObj₁Equiv τ (0 : TopCat.I)).property
  change 1 < (TopCat.toSSetObj₁Equiv τ 0).val at hi
  change (TopCat.toSSetObj₁Equiv τ 0).val = _ at he
  simp [crossingSimplex, TopCat.pathEquiv, TopCat.I.homeomorph, crossingPath] at he
  change (TopCat.toSSetObj₁Equiv τ 0).val = 4 * (0 : ℝ) at he
  linarith

def leftChainMap : chains (TopCat.of (Iio (3 : ℝ))) ⟶ chains (TopCat.of ℝ) :=
  (SSet.chainComplexMap (TopCat.toSSet.map leftInclusion) coefficients).f 1

def rightChainMap : chains (TopCat.of (Ioi (1 : ℝ))) ⟶ chains (TopCat.of ℝ) :=
  (SSet.chainComplexMap (TopCat.toSSet.map rightInclusion) coefficients).f 1

/-- The actual difference map π₁(ξ,η)=ξ−η in the source. -/
def chainDifference :
    (chains (TopCat.of (Iio (3 : ℝ))) × chains (TopCat.of (Ioi (1 : ℝ)))) →+
      chains (TopCat.of ℝ) :=
  leftChainMap.hom.toAddMonoidHom.coprod (-rightChainMap.hom.toAddMonoidHom)

/-- I.7.10: the indicated singular simplex is absent from the image of π₁. -/
theorem crossing_not_mem_range :
    (TopCat.toSSet.obj (TopCat.of ℝ)).ιChainComplex (R := coefficients) crossingSimplex (1 : ℤ) ∉
      Set.range chainDifference := by
  have hl := chainMap_coefficient_eq_zero coefficients
    (TopCat.toSSet.map leftInclusion) crossingSimplex crossing_not_from_left
  have hr := chainMap_coefficient_eq_zero coefficients
    (TopCat.toSSet.map rightInclusion) crossingSimplex crossing_not_from_right
  have hone := ι_simplexCoefficient coefficients crossingSimplex crossingSimplex
  simp only [↓reduceIte] at hone
  have hone' := congrArg (fun k : coefficients ⟶ coefficients ↦ k (1 : ℤ)) hone
  rintro ⟨⟨ξ, η⟩, h⟩
  have hl' := congrArg (fun k : chains (TopCat.of (Iio (3 : ℝ))) ⟶ coefficients ↦ k ξ) hl
  have hr' := congrArg (fun k : chains (TopCat.of (Ioi (1 : ℝ))) ⟶ coefficients ↦ k η) hr
  have he := congrArg (fun z ↦ simplexCoefficient coefficients crossingSimplex z) h
  change simplexCoefficient coefficients crossingSimplex (leftChainMap ξ + -rightChainMap η) = _ at he
  change simplexCoefficient coefficients crossingSimplex (leftChainMap ξ) = 0 at hl'
  change simplexCoefficient coefficients crossingSimplex (rightChainMap η) = 0 at hr'
  change simplexCoefficient coefficients crossingSimplex
    ((TopCat.toSSet.obj (TopCat.of ℝ)).ιChainComplex (R := coefficients) crossingSimplex (1 : ℤ)) = 1 at hone'
  rw [map_add, map_neg, hl', hr', hone'] at he
  norm_num at he

theorem chainDifference_not_surjective : ¬ Surjective chainDifference := by
  intro h
  apply crossing_not_mem_range
  exact h _

/-- The first half of t ↦ 4t, reparametrized onto the unit interval, lies in U. -/
def firstPiece : C(unitInterval, Iio (3 : ℝ)) where
  toFun t := ⟨2 * (t : ℝ), by have ht := t.property.2; change 2 * (t : ℝ) < 3; linarith⟩
  continuous_toFun := by fun_prop

/-- The second half, reparametrized onto the unit interval, lies in V. -/
def secondPiece : C(unitInterval, Ioi (1 : ℝ)) where
  toFun t := ⟨2 + 2 * (t : ℝ), by have ht := t.property.1; change 1 < 2 + 2 * (t : ℝ); linarith⟩
  continuous_toFun := by fun_prop

theorem firstPiece_eq (t : unitInterval) :
    (firstPiece t : ℝ) = 4 * ((t : ℝ) / 2) := by
  change 2 * (t : ℝ) = _
  ring

theorem secondPiece_eq (t : unitInterval) :
    (secondPiece t : ℝ) = 4 * ((1 + (t : ℝ)) / 2) := by
  change 2 + 2 * (t : ℝ) = _
  ring

theorem subdivision_endpoints : (firstPiece 0 : ℝ) = 0 ∧ (firstPiece 1 : ℝ) = 2 ∧
    (secondPiece 0 : ℝ) = 2 ∧ (secondPiece 1 : ℝ) = 4 := by
  norm_num [firstPiece, secondPiece]

end ANNS.AlgebraicTopology.MayerVietorisCounterexample
