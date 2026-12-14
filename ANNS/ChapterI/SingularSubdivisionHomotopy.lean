module

public import ANNS.ChapterI.SingularSubdivisionOperators

/-! # The actual singular subdivision is chain homotopic to the identity -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory
open scoped Simplicial Classical

namespace ANNS.SingularSubdivision

open SimplicialCochains SmallSingular
universe u
variable (X : Type u) [TopologicalSpace X]

def correctionComponent (i j : ℕ) (h : (ComplexShape.down ℕ).Rel j i) :
    (integerComplex (singular X)).X i ⟶ (integerComplex (singular X)).X j := by
  have hj : i+1=j := h
  subst j
  exact ModuleCat.ofHom (correction X i)

theorem nullCorrectionMap_eq : Homotopy.nullHomotopicMap' (correctionComponent X)=
    𝟙 (integerComplex (singular X))-subdivisionMap X := by
  ext n : 1
  cases n with
  | zero =>
    rw [Homotopy.nullHomotopicMap'_f_of_not_rel_left (k₁ := 1) (by rfl) (by intro l; simp)]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact correction_boundary_zero X x
  | succ n =>
    rw [Homotopy.nullHomotopicMap'_f (k₂ := n+2) (k₀ := n) (by rfl) (by rfl)]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change correction X n (((integerComplex (singular X)).d (n+1) n).hom x)+
      ((integerComplex (singular X)).d (n+2) (n+1)).hom (correction X (n+1) x)=
        x-subdivision X (n+1) x
    rw [correction_boundary]
    abel

def subdivisionHomotopy : Homotopy (𝟙 (integerComplex (singular X))) (subdivisionMap X) :=
  Homotopy.equivSubZero.symm
    ((Homotopy.ofEq (nullCorrectionMap_eq X).symm).trans
      (Homotopy.nullHomotopy' (correctionComponent X)))

theorem subdivisionHomotopy_component (n : ℕ) :
    (subdivisionHomotopy X).hom n (n+1)=ModuleCat.ofHom (correction X n) := by
  simp [subdivisionHomotopy,Homotopy.equivSubZero,Homotopy.trans,Homotopy.ofEq,
    Homotopy.nullHomotopy',Homotopy.nullHomotopy,correctionComponent]
  rfl

end ANNS.SingularSubdivision
