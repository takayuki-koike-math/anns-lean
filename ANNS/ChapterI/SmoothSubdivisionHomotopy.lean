module

public import ANNS.ChapterI.SmoothSubdivisionOperators

/-! # The actual smooth subdivision is chain homotopic to the identity -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory
open scoped Simplicial Classical

namespace ANNS.SmoothSubdivision
open SimplicialCochains SmoothSingular

universe u v
variable (E : Type v) (M : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]

def correctionComponent (i j : ℕ) (h : (ComplexShape.down ℕ).Rel j i) :
    (integerComplex (simplicial E M)).X i ⟶ (integerComplex (simplicial E M)).X j := by
  have hj : i+1=j := h
  subst j
  exact ModuleCat.ofHom (correction E M i)

theorem nullCorrectionMap_eq : Homotopy.nullHomotopicMap' (correctionComponent E M)=
    𝟙 (integerComplex (simplicial E M))-subdivisionMap E M := by
  ext n : 1
  cases n with
  | zero =>
    rw [Homotopy.nullHomotopicMap'_f_of_not_rel_left (k₁ := 1) (by rfl) (by intro l; simp)]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact correction_boundary_zero E M x
  | succ n =>
    rw [Homotopy.nullHomotopicMap'_f (k₂ := n+2) (k₀ := n) (by rfl) (by rfl)]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change correction E M n (((integerComplex (simplicial E M)).d (n+1) n).hom x)+
      ((integerComplex (simplicial E M)).d (n+2) (n+1)).hom (correction E M (n+1) x)=
        x-subdivision E M (n+1) x
    rw [correction_boundary]
    abel

def subdivisionHomotopy : Homotopy (𝟙 (integerComplex (simplicial E M))) (subdivisionMap E M) :=
  Homotopy.equivSubZero.symm
    ((Homotopy.ofEq (nullCorrectionMap_eq E M).symm).trans
      (Homotopy.nullHomotopy' (correctionComponent E M)))

theorem subdivisionHomotopy_component (n : ℕ) :
    (subdivisionHomotopy E M).hom n (n+1)=ModuleCat.ofHom (correction E M n) := by
  simp [subdivisionHomotopy,Homotopy.equivSubZero,Homotopy.trans,Homotopy.ofEq,
    Homotopy.nullHomotopy',Homotopy.nullHomotopy,correctionComponent]
  rfl

end ANNS.SmoothSubdivision
