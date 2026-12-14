module

public import ANNS.ChapterI.IntegerCurrentComplex
public import ANNS.ChapterI.FormDegreeBounds
public import ANNS.ChapterI.FiniteCoefficientCurrents

/-! # The cube current Poincare computation in geometric integer degree

The complex has actual signed LF currents in degree q=n-p and zero above
n. The ordinary dimension cutoff proves that its objects vanish for q<0.
On the cube its homology is the coefficient dual in degree zero and zero
in every other integer degree, including both ends and dimension zero.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open CategoryTheory TopologicalSpace

namespace ANNS.EuclideanCurrents
open ExteriorDerivative

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    (U : Opens E) (n : ℕ)

local instance instGeometricCubeConstSMul : ∀ p,ContinuousConstSMul ℂ (Tests E F p U) :=
  fun _ ↦ TestComplexScalarContinuity.instContinuousConstSMul U

def geometricComplex := ContinuousDualComplex.integerComplex (fun p ↦ testD E F p U)
  (fun p ↦ testD_comp_testD E F p U) n

abbrev GeometricCohomology (q : ℤ) := (geometricComplex (F := F) U n).homology q

def geometricObjectEquiv (p : ℕ) : (geometricComplex (F := F) U n).X ((n : ℤ)-p) ≃ₗ[ℂ]
    Current (F := F) U p := ContinuousDualComplex.integerObjectEquiv _ _ n p

def geometricSignedEquiv (p : ℕ) : GeometricCohomology (F := F) U n ((n : ℤ)-p) ≃ₗ[ℂ]
    SignedCohomology (F := F) U n p := ContinuousDualComplex.integerHomologyEquiv _ _ n p

def geometricUnsignedEquiv (p : ℕ) : GeometricCohomology (F := F) U n ((n : ℤ)-p) ≃ₗ[ℂ]
    Cohomology (F := F) U p := ContinuousDualComplex.integerUnsignedEquiv _ _ n p

theorem geometricObject_above (q : ℤ) (hq : (n : ℤ)<q) :
    Subsingleton ((geometricComplex (F := F) U n).X q) :=
  ContinuousDualComplex.integerObject_above _ _ n q hq

theorem geometricHomology_above (q : ℤ) (hq : (n : ℤ)<q) :
    Subsingleton (GeometricCohomology (F := F) U n q) :=
  ContinuousDualComplex.integerHomology_above _ _ n q hq

variable [FiniteDimensional ℝ E]

theorem geometricObject_below (hn : Module.finrank ℝ E=n) (q : ℤ) (hq : q<0) :
    Subsingleton ((geometricComplex (F := F) U n).X q) := by
  let p := ((n : ℤ)-q).toNat
  have he : (n : ℤ)-(p : ℤ)=q := by dsimp [p]; omega
  have hp : Module.finrank ℝ E<p := by rw [hn]; dsimp [p]; omega
  let := FormDegreeBounds.euclideanTests_subsingleton (F := F) U p hp
  let := ContinuousDualComplex.current_subsingleton (C := fun p ↦ Tests E F p U) p
  let e : (geometricComplex (F := F) U n).X q ≃ₗ[ℂ] Current (F := F) U p :=
    ContinuousDualComplex.integerObjectEquivAt _ _ n p q he
  exact ⟨fun a b ↦ e.injective (Subsingleton.elim _ _)⟩

theorem geometricHomology_below (hn : Module.finrank ℝ E=n) (q : ℤ) (hq : q<0) :
    Subsingleton (GeometricCohomology (F := F) U n q) := by
  let p := ((n : ℤ)-q).toNat
  have he : (n : ℤ)-(p : ℤ)=q := by dsimp [p]; omega
  have hp : Module.finrank ℝ E<p := by rw [hn]; dsimp [p]; omega
  let := FormDegreeBounds.euclideanTests_subsingleton (F := F) U p hp
  let : Subsingleton (Cohomology (F := F) U p) := ContinuousDualComplex.quotient_subsingleton _ _ p
  let e : GeometricCohomology (F := F) U n q ≃ₗ[ℂ] Cohomology (F := F) U p :=
    ContinuousDualComplex.integerUnsignedEquivAt _ _ n p q he
  exact ⟨fun a b ↦ e.injective (Subsingleton.elim _ _)⟩

variable [CompleteSpace F]

def geometricCubeZeroEquiv (n : ℕ) :
    GeometricCohomology (F := F) (CompactCube.standardDomain n) n 0 ≃ₗ[ℂ] StrongDual ℂ F :=
  (ContinuousDualComplex.integerUnsignedEquivAt _ _ n n 0 (sub_self _)).trans
    (CompactCube.Coefficients.standardCubeTopEquiv F n)

theorem geometricCube_off_zero (n : ℕ) (q : ℤ) (hq : q ≠ 0) :
    Subsingleton (GeometricCohomology (F := F) (CompactCube.standardDomain n) n q) := by
  by_cases hb : (n : ℤ)<q
  · exact geometricHomology_above (F := F) (CompactCube.standardDomain n) n q hb
  · let p := ((n : ℤ)-q).toNat
    have he : (n : ℤ)-(p : ℤ)=q := by dsimp [p]; omega
    have hp : p ≠ n := by omega
    let := standardCube_off_top (F := F) n p hp
    let e : GeometricCohomology (F := F) (CompactCube.standardDomain n) n q ≃ₗ[ℂ]
        Cohomology (F := F) (CompactCube.standardDomain n) p :=
      ContinuousDualComplex.integerUnsignedEquivAt _ _ n p q he
    exact ⟨fun a b ↦ e.injective (Subsingleton.elim _ _)⟩

def geometricCubeFiniteRankEquiv (n r : ℕ) :
    GeometricCohomology (F := Fin r → ℂ) (CompactCube.standardDomain n) n 0 ≃ₗ[ℂ] (Fin r → ℂ) :=
  (geometricCubeZeroEquiv n).trans (FiniteCoefficientCurrents.dualEquiv r)

end ANNS.EuclideanCurrents
