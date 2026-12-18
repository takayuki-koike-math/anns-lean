module

public import Oka.NormalizeDescentOpen
public import Oka.NormalizeModificationDescent

/-! Over a normal base a modification preserves the ring sheaf and the derived direct image in degree zero. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Second FiniteMap
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {p x y : X} {U D : Opens X} {f g : X → ℂ}
variable {r s : Y → ℂ}
variable {j : TopCat.of Y ⟶ TopCat.of X} {q : Y}
variable {u : Grauert.Map B A j}
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (h : IsModification u)

namespace IsModification

include h

/-- Every section on the inverse image descends uniquely. -/
theorem sections (n : ∀ x ∈ U, NormalAt A x) :
    Function.Bijective (pull u.ringMap U) :=
  sections_bijective h.onto fun x hx => h.descends (n x hx)

theorem restriction_iso (n : ∀ x ∈ U, NormalAt A x) :
    IsIso (Locality.sub_map u U).ringMap :=
  structure_open h.onto h.proper fun x hx => h.descends (n x hx)

theorem structure_iso (n : Normal A) : IsIso u.ringMap :=
  iso_of_descends h.onto fun x => h.descends (n x)

theorem unit_iso (n : Normal A) : IsIso (pullUnit u) :=
  pullUnit_iso h.onto fun x => h.descends (n x)

def degreeZero (n : Normal A) :
    ((direct u.ringMap).rightDerived 0).obj (SheafOfModules.unit B.R) ≅
      SheafOfModules.unit A.R :=
  derived_zero h.onto fun x => h.descends (n x)

end IsModification
end Oka.Grauert.Normalize
