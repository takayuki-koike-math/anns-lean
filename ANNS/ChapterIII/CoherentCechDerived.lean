module

public import ANNS.ChapterIII.CoherentCechLeray
public import ANNS.ChapterIII.CartanSerreScalars
public import ANNS.ChapterIII.CartanSerreQuotient

/-! # III.2.174. Every finite Leray presentation gives the intrinsic topology on II.3.61 -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1870000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.SectionTopology.Cech

open Oka.Grauert Oka.Transfer
open ANNS.ChapterII ANNS.ChapterII.OrderedCech
open Set
open scoped ANNS.ChapterIII.SectionTopology
variable {X : AnalyticSpace} {M : SheafOfModules.{0} X.R}
variable {ι κ : Type} {U : ι → Opens X} {V : κ → Opens X}
variable [Models M]
open ANNS.CompactCohomology ANNS.TopologicalCohomology
open OrderedCech.Comparison Oka.Grauert.Serre
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CartanSerre
open ANNS.ChapterII.Underlying

variable (M)

abbrev derivedGroup (q : ℕ) := (D X.R q).obj M

def derived (u : Leray (ab M) U) (q : ℕ) :
    let _ := scalarModule M X.scalars q
    Classes M U q ≃ₗ[ℂ] derivedGroup M q :=
  let _ := scalarModule M X.scalars q
  let _ := complexModule X.scalars M q
  (comparison M u q).trans (linearComparison M X.scalars q).symm

theorem derived_compare (u : Leray (ab M) U) (q : ℕ) (a : Classes M U q) :
    Underlying.compare M q (derived M u q a) =
      kappa (ab M) q u.1 (ordered M U q a) := by
  let _ := scalarModule M X.scalars q
  let _ := complexModule X.scalars M q
  exact (linearComparison M X.scalars q).apply_symm_apply (comparison M u q a)

theorem derived_refine (r : Refines U V) (u : Leray (ab M) U) (v : Leray (ab M) V)
    (q : ℕ) (a : Classes M U q) :
    derived M v q (onClasses M r q a) = derived M u q a :=
  congrArg (linearComparison M X.scalars q).symm (comparison_refine M r u v q a)

abbrev derivedTopology (q : ℕ) : TopologicalSpace (derivedGroup M q) :=
  let _ := scalarModule M X.scalars q
  moduleTopology ℂ (derivedGroup M q)

def toDerived (u : Leray (ab M) U) (q : ℕ) (x : Cycles M U q) :
    derivedGroup M q := derived M u q (classMap M U q x)

abbrev HasQuotientTopology (u : Leray (ab M) U) (q : ℕ) : Prop :=
  let _ := derivedTopology M q
  Topology.IsQuotientMap (toDerived M u q)

abbrev cycleTopology (U : ι → Opens X) (q : ℕ) :
    TopologicalSpace (Cycles M U q) := inferInstance

end ANNS.ChapterIII.SectionTopology.Cech


