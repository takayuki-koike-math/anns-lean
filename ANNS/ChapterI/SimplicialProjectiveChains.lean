module

public import ANNS.ChapterI.IntegralSimplicialCochainEvaluation
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.DerivedCategory.KProjective

/-! # Actual free integer simplicial chains are projective

Mathlib's theorem for nonnegative projective complexes turns an actual
integer homology isomorphism into a chain homotopy equivalence with the
specified chain map as its forward map.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Limits HomologicalComplex
open scoped Simplicial

namespace ANNS.Integral.SimplicialCochains

universe u

theorem integerCoefficient_projective : Projective (ModuleCat.of ℤ (ULift.{u} ℤ)) := by
  infer_instance

theorem integerChain_projective (X : SSet.{u}) (n : ℕ) : Projective ((integerComplex X).X n) := by
  let : Projective (ModuleCat.of ℤ (ULift.{u} ℤ)) := integerCoefficient_projective
  change Projective (∐ fun _ : X _⦋n⦌ ↦ ModuleCat.of ℤ (ULift.{u} ℤ))
  infer_instance

theorem chainHomotopyEquiv_exists_of_homology {X Y : SSet.{u}} (f : X ⟶ Y)
    (h : ∀ n,Function.Bijective (SSet.homologyMap f (ModuleCat.of ℤ (ULift.{u} ℤ)) n).hom) :
    ∃ e : HomotopyEquiv (integerComplex X) (integerComplex Y),
      e.hom=SSet.chainComplexMap f (ModuleCat.of ℤ (ULift.{u} ℤ)) := by
  let : ∀ n,Projective ((integerComplex X).X n) := integerChain_projective X
  let : ∀ n,Projective ((integerComplex Y).X n) := integerChain_projective Y
  let φ := SSet.chainComplexMap f (ModuleCat.of ℤ (ULift.{u} ℤ))
  have hφ : QuasiIso φ := by
    constructor
    intro n
    apply (quasiIsoAt_iff_isIso_homologyMap φ n).mpr
    exact (LinearEquiv.ofBijective (HomologicalComplex.homologyMap φ n).hom
      (h n)).toModuleIso.isIso_hom
  exact (ChainComplex.quasiIso_iff_of_projective φ).mp hφ

def chainHomotopyEquivOfHomology {X Y : SSet.{u}} (f : X ⟶ Y)
    (h : ∀ n,Function.Bijective (SSet.homologyMap f (ModuleCat.of ℤ (ULift.{u} ℤ)) n).hom) :
    HomotopyEquiv (integerComplex X) (integerComplex Y) :=
  (chainHomotopyEquiv_exists_of_homology f h).choose

theorem chainHomotopyEquivOfHomology_hom {X Y : SSet.{u}} (f : X ⟶ Y)
    (h : ∀ n,Function.Bijective (SSet.homologyMap f (ModuleCat.of ℤ (ULift.{u} ℤ)) n).hom) :
    (chainHomotopyEquivOfHomology f h).hom=SSet.chainComplexMap f (ModuleCat.of ℤ (ULift.{u} ℤ)) :=
  (chainHomotopyEquiv_exists_of_homology f h).choose_spec

end ANNS.Integral.SimplicialCochains
