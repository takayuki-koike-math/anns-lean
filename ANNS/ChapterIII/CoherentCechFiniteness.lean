module

public import ANNS.ChapterIII.CoherentSteinLeray
public import ANNS.ChapterIII.CoherentCechShrinking
public import ANNS.ChapterIII.CartanSerreHausdorff

/-! # III.2.174 and III.2.121(i). Čech quotient topologies for the original derived functor -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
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
variable [c : CompactSpace R.space]

abbrev Cycles (U : ι → Opens R.space) (q : ℕ) :=
  let _ := models h m
  Cech.Cycles (X := OkaSpace.analytic h) M U q

abbrev cycleTopology (U : ι → Opens R.space) (q : ℕ) : TopologicalSpace (Cycles h m U q) :=
  let _ := models h m
  Cech.cycleTopology (X := OkaSpace.analytic h) M U q

def derived (u : Leray (sheaf M) U) (q : ℕ) :
    let _ := scalars h m U q
    let _ := scalarModule M R.scalar q
    Classes h m U q ≃ₗ[ℂ] cohomology R M q :=
  let _ := models h m
  Cech.derived (X := OkaSpace.analytic h) M u q

omit c in
theorem derived_compare (u : Leray (sheaf M) U) (q : ℕ) (z : Classes h m U q) :
    Underlying.compare M q (derived h m u q z) =
      kappa (sheaf M) q u.1 (ordered h m U q z) := by
  let _ := models h m
  exact Cech.derived_compare (X := OkaSpace.analytic h) M u q z

omit c in
theorem refine (r : Refinement (X := TopCat.of R.space) U V) (u : Leray (sheaf M) U)
    (v : Leray (sheaf M) V) (q : ℕ) (z : Classes h m U q) :
    derived h m v q (restriction h m r q z) = derived h m u q z := by
  let _ := models h m
  exact Cech.derived_refine (X := OkaSpace.analytic h) M r u v q z

abbrev classOfCycle (U : ι → Opens R.space) (q : ℕ) (x : Cycles h m U q) : Classes h m U q :=
  let _ := models h m
  Cech.classMap (X := OkaSpace.analytic h) M U q x

include h m in
theorem finite_leray : ∃ (J : Type) (_ : Finite J) (W : J → Opens R.space), Leray (sheaf M) W := by
  let _ := models h m
  let _ : CompactSpace (OkaSpace.analytic h) := c
  obtain ⟨P⟩ := Cech.stein_pair (OkaSpace.analytic h)
  exact ⟨P.I,P.finite,P.small,Cech.SteinPair.small_leray (X := OkaSpace.analytic h) M P⟩

theorem quotient [Finite ι] (u : Leray (sheaf M) U) (q : ℕ) :
    let _ := topology h m U q
    let _ := cycleTopology h m U q
    let _ := CartanSerre.topology M q
    T2Space (Classes h m U q) ∧
      Topology.IsQuotientMap (fun x : Cycles h m U q ↦ derived h m u q (classOfCycle h m U q x)) := by
  let _ := models h m
  let _ : CompactSpace (OkaSpace.analytic h) := c
  exact (Cech.quotient_derived (X := OkaSpace.analytic h) M u q).2

include h m in
theorem finite_hausdorff (q : ℕ) :
    let _ := scalarModule M R.scalar q
    let _ := CartanSerre.topology M q
    FiniteDimensional ℂ (cohomology R M q) ∧ T2Space (cohomology R M q) := by
  let _ := models h m
  let _ : CompactSpace (OkaSpace.analytic h) := c
  let _ := scalarModule M R.scalar q
  let f : FiniteDimensional ℂ (cohomology R M q) := Cech.finite (X := OkaSpace.analytic h) M q
  exact ⟨f,CartanSerre.module_hausdorff _⟩

include h in
theorem locally_free_finite (l : Modules.FiniteLocallyFree (X := R.space.toRingedSpace) M)
    (q : ℕ) :
    let _ := scalarModule M R.scalar q
    let _ := CartanSerre.topology M q
    FiniteDimensional ℂ (cohomology R M q) ∧ T2Space (cohomology R M q) :=
  finite_hausdorff h (coherent_of_finite_locally_free (S := R.space.toRingedSpace) h.coherent l) q

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CoherentCech

