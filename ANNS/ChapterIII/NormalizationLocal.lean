module

public import ANNS.ChapterIII.OkaSpaceAtlas
public import Oka.NormalizeNormalDomain

/-! # ANNS III.2.167. Normality in terms of the actual local rings -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1310000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Normalization

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Set Filter
open Coherence
open Oka.Grauert.Normalize
open scoped Topology
variable {R T : LocRingSpC} {x : R.space} {U V : Opens R.space}

def NormalPoint (R : LocRingSpC) (x : R.space) : Prop :=
  IsDomain (LocalRing R x) ∧ IsIntegrallyClosed (LocalRing R x)

def NormalSpace (R : LocRingSpC) : Prop := ∀ x, NormalPoint R x

theorem normal_transport {A B : Type} [CommRing A] [CommRing B] (e : A ≃+* B)
    (h : IsDomain A ∧ IsIntegrallyClosed A) : IsDomain B ∧ IsIntegrallyClosed B :=
  let := h.1
  let := h.2
  ⟨Function.Injective.isDomain e.symm e.symm.injective, IsIntegrallyClosed.of_equiv e⟩

theorem normal_point_iff (h : IsComplexSpace R) (r : Reduced R) (x : R.space) :
    NormalPoint R x ↔ NormalAt (ReducedFunctions.functions h r) x := by
  rw [normalAt_iff_domain (ReducedFunctions.atlas h r)]
  let : CommRing (baseStalk (ReducedFunctions.functions h r) x) :=
    Oka.Grauert.StalkRing.ring (ReducedFunctions.functions h r).trivialThickening x
  let e : LocalRing R x ≃+* baseStalk (ReducedFunctions.functions h r) x := forgetStalk R x
  exact ⟨normal_transport e,normal_transport e.symm⟩

theorem normal_space_iff (h : IsComplexSpace R) (r : Reduced R) :
    NormalSpace R ↔ Normal (ReducedFunctions.functions h r) :=
  forall_congr' (normal_point_iff h r)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Normalization


