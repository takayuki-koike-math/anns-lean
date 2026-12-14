module

public import ANNS.ChapterI.SimplicialCochainEvaluation
public import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex

/-! # Actual chains of a simplicial subcomplex embed degree by degree

The degreewise projection discards simplices outside the subcomplex.
It is only a degreewise linear retraction, not a chain retraction. The
inclusion is an actual chain map, and its image is closed under boundary.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Limits
open scoped Simplicial Classical

namespace ANNS.SubcomplexChains

universe u v w
variable {C : Type v} [Category.{w} C] [Preadditive C] [HasCoproducts.{u} C]
    {X : SSet.{u}} (A : X.Subcomplex) (R : C)

def degreeRetraction (n : ℕ) : (X.chainComplex R).X n ⟶ ((A : SSet).chainComplex R).X n :=
  Sigma.desc (fun s ↦ if hs : s ∈ A.obj _ then (A : SSet).ιChainComplex ⟨s,hs⟩ else 0)

theorem generator_retraction (n : ℕ) (s : X _⦋n⦌) :
    X.ιChainComplex s ≫ degreeRetraction A R n=
      if hs : s ∈ A.obj _ then (A : SSet).ιChainComplex ⟨s,hs⟩ else 0 := by
  simp [degreeRetraction,SSet.ιChainComplex]

theorem inclusion_retraction (n : ℕ) :
    (SSet.chainComplexMap A.ι R).f n ≫ degreeRetraction A R n=𝟙 _ := by
  apply SSet.chainComplex_hom_ext
  intro s
  rw [← Category.assoc,SSet.ι_chainComplexMap_f,Category.comp_id]
  change X.ιChainComplex s.val ≫ degreeRetraction A R n=(A : SSet).ιChainComplex s
  rw [generator_retraction,dite_eq_left s.property]
  rfl

end ANNS.SubcomplexChains

namespace ANNS.SubcomplexChains
open SimplicialCochains

universe u
variable {X : SSet.{u}} (A : X.Subcomplex)

abbrev inclusion := SSet.chainComplexMap A.ι (ModuleCat.of ℤ (ULift.{u} ℤ))

theorem inclusion_injective (n : ℕ) : Function.Injective ((inclusion A).f n).hom := by
  have hi : Function.LeftInverse (degreeRetraction A (ModuleCat.of ℤ (ULift.{u} ℤ)) n).hom
      ((inclusion A).f n).hom := by
    intro x
    exact congrArg (fun f : (integerComplex (A : SSet)).X n ⟶ (integerComplex (A : SSet)).X n ↦ f.hom x)
      (inclusion_retraction A (ModuleCat.of ℤ (ULift.{u} ℤ)) n)
  exact hi.injective

def chains (n : ℕ) : Submodule ℤ ((integerComplex X).X n) := ((inclusion A).f n).hom.range

instance (n : ℕ) : Module ℤ (chains A n) := (chains A n).module

def chainsEquiv (n : ℕ) : (integerComplex (A : SSet)).X n ≃ₗ[ℤ] chains A n :=
  LinearEquiv.ofInjective ((inclusion A).f n).hom (inclusion_injective A n)

theorem chainsEquiv_apply (n : ℕ) (x : (integerComplex (A : SSet)).X n) :
    (chainsEquiv A n x).val=((inclusion A).f n).hom x := rfl

theorem inclusion_boundary (i j : ℕ) (x : (integerComplex (A : SSet)).X i) :
    ((inclusion A).f j).hom (((integerComplex (A : SSet)).d i j).hom x)=
      ((integerComplex X).d i j).hom (((inclusion A).f i).hom x) :=
  congrArg (fun f : (integerComplex (A : SSet)).X i ⟶ (integerComplex X).X j ↦ f.hom x)
    ((inclusion A).comm i j).symm

theorem boundary_mem (i j : ℕ) {x : (integerComplex X).X i} (hx : x ∈ chains A i) :
    ((integerComplex X).d i j).hom x ∈ chains A j := by
  obtain ⟨y,rfl⟩ := hx
  refine ⟨((integerComplex (A : SSet)).d i j).hom y,?_⟩
  exact congrArg (fun f : (integerComplex (A : SSet)).X i ⟶ (integerComplex X).X j ↦ f.hom y)
    ((inclusion A).comm i j).symm

theorem chainsEquiv_boundary (i j : ℕ) (x : (integerComplex (A : SSet)).X i) :
    (chainsEquiv A j (((integerComplex (A : SSet)).d i j).hom x)).val=
      ((integerComplex X).d i j).hom (chainsEquiv A i x).val :=
  congrArg (fun f : (integerComplex (A : SSet)).X i ⟶ (integerComplex X).X j ↦ f.hom x)
    ((inclusion A).comm i j).symm

end ANNS.SubcomplexChains
