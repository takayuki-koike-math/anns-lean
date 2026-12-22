module

public import ANNS.ChapterIII.NormalizationTheorem

/-! # Evaluation of the given sheaf after passage to ANNS and back to a reduced analytic model -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.OkaSpace

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Set
open Coherence
open Oka Oka.Grauert Oka.Grauert.AnalyticSpace
variable {X Y Z : AnalyticSpace}
open Oka.Grauert.StalkRing Oka.Grauert.Normalize Oka.Transfer
variable {V : Type} [TopologicalSpace V] [T2Space V] [LocallyCompactSpace V]
  [SecondCountableTopology V] {A : Oka.Stein.Functions V}

theorem germ_value (X : AnalyticSpace) (x : X)
    (s : ComplexGeometry.LocalRing (object X) x) :
    (object X).germValue x s = X.residue x (atStalk X x s) := by
  let z := X.residue x (atStalk X x s)
  change _ = z
  rw [← LocalCoordinates.scalar_value (object X) x z,← sub_eq_zero,← map_sub,
    LocRingSpC.germValue_eq_zero]
  intro k
  apply (Oka.Grauert.StalkRing.unit_iff X.T X.atlas _).mp (k.map (atStalk X x))
  rw [map_sub]
  change X.residue x (atStalk X x s - atStalk X x
    ((presheaf X).germ ⊤ x trivial (X.scalars z))) = 0
  rw [atStalk_germ]
  change X.residue x (atStalk X x s - X.scalarAt x z) = 0
  rw [map_sub,X.residue_scalar]
  exact sub_self _

theorem section_value (X : AnalyticSpace) {U : Opens X} (x : U) (s : Oka.Transfer.Coeff X.R U) :
    (object X).value x s = X.A.ev x (X.T.map U s) := by
  refine (germ_value X x.val ((presheaf X).germ U x.val x.property s)).trans ?_
  rw [atStalk_germ]
  exact eval_germ X.T x.property s

theorem reduced_model (a : Grauert.Atlas A) : Reduced (object (ofReduced a)) := by
  intro x
  let e := atStalk (ofReduced a) x
  let : CommRing ((ofReduced a).LocalRing x) := AnalyticSpace.localComm (ofReduced a) x
  let : IsReduced ((ofReduced a).LocalRing x) := reduced_stalk A x
  exact isReduced_of_injective e e.injective

theorem recover_functions (a : Grauert.Atlas A) :
    ReducedFunctions.functions (complex (ofReduced a)) (reduced_model a) = A := by
  cases A
  unfold ReducedFunctions.functions
  congr 1
  funext U x
  exact RingHom.ext (section_value (ofReduced a) x)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.OkaSpace
