module

public import ANNS.ChapterIII.CechFiniteNatural
public import ANNS.ChapterIII.CoherentCechFiniteness

/-! # ANNS III.2.161, (218). The topology on the original derived functor -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CoherentCech

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Set
open Coherence
variable {R T : LocRingSpC} {x : R.space} {K : Set R.space}
open ANNS.ChapterII.OrderedCech
open ANNS.ChapterIII.SectionTopology
open scoped ANNS.ChapterIII.SectionTopology.Cech
variable {ι κ : Type} {U : ι → Opens R.space} {V : κ → Opens R.space}
variable {M : SheafOfModules.{0} (structureSheaf R)}
variable (h : IsComplexSpace R) (m : Coherent M)
open ANNS.ChapterII.OrderedCech.Comparison
open CartanSerre (scalarModule cohomology)

/-- Intrinsic even on a nonreduced complex space, on the group from II.3.61. -/
@[instance_reducible] def intrinsic (q : ℕ) : TopologicalSpace (cohomology R M q) :=
  let _ := models h m
  Cech.intrinsic (X := OkaSpace.analytic h) M q

variable [Countable ι] (u : Leray (sheaf M) U) (q : ℕ)

def lerayHomeo (u : Leray (sheaf M) U) :
    let _ := scalars h m U q
    let _ := scalarModule M R.scalar q
    let _ := topology h m U q
    let _ := intrinsic h m q
    Classes h m U q ≃L[ℂ] cohomology R M q := by
  let _ := models h m
  let Z := OkaSpace.analytic h
  let _ := scalars h m U q
  let _ := scalarModule M R.scalar q
  let _ := topology h m U q
  let _ := intrinsic h m q
  refine ⟨derived h m u q,?_,?_⟩
  · unfold intrinsic
    rw [← Cech.natural_eq (X := Z) M u q]
    let _ := Cech.naturalTopology (X := Z) M u q
    let _ : Module ℂ (Cech.derivedGroup (X:=Z) M q) := scalarModule M Z.scalars q
    exact (Cech.lerayHomeo (X := Z) M u q).continuous
  · unfold intrinsic
    rw [← Cech.natural_eq (X := Z) M u q]
    let _ := Cech.naturalTopology (X := Z) M u q
    let _ : Module ℂ (Cech.derivedGroup (X:=Z) M q) := scalarModule M Z.scalars q
    exact (Cech.lerayHomeo (X := Z) M u q).symm.continuous

theorem lerayHomeo_apply (z : Classes h m U q) :
    lerayHomeo h m q u z = derived h m u q z := rfl

theorem formula_218 (u : Leray (sheaf M) U) :
    let _ := cycleTopology h m U q
    let _ := intrinsic h m q
    Topology.IsQuotientMap (fun v : Cycles h m U q =>
      derived h m u q (classOfCycle h m U q v)) := by
  let _ := models h m
  exact Cech.quotient_218 (X := OkaSpace.analytic h) M u q

theorem finite_eq :
    let _ := scalarModule M R.scalar q
    FiniteDimensional ℂ (cohomology R M q) → intrinsic h m q = CartanSerre.topology (R:=R) M q := by
  let _ := models h m
  exact Cech.intrinsic_finite (X := OkaSpace.analytic h) M q

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CoherentCech
