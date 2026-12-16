module

public import Oka.DimensionRestriction
public import Oka.LocalFibreExcision

/-! Relative cohomological dimension is determined by the closed support in one fibre. This holds for arbitrary base points. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.LocalAdic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {V W : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g)
variable {M N : SheafOfModules.{0} R} {L : SheafOfModules.{0} S}
open Cartan Parameter Stein.Open ComplexStalk StalkRing StalkModule Adic
variable (M) (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
open Locality
variable {I : Ideal (stalk S p)} (P : Equations S p I)

variable (a : Atlas A) (b : Atlas B)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (hf : ProperSupport f M)
variable (hp : P.closedAt D)
variable (hi : I ≤ maximal D p)


include a b c hf hp hi

theorem dimension_open :
    AtMost u q p (moduleSupport M) ↔ AtMost (openLift u P.U) q P.x (moduleSupport (localSource (f := f) M P.U)) := by
  let _ := P.U.isOpen.locallyCompactSpace
  let _ := (pre f P.U).isOpen.locallyCompactSpace
  refine ⟨?_,dimension_of_open u M q P.U P.x⟩
  intro h
  apply (Adic.on_support_fibre (openLift u P.U) (localSource (f := f) M P.U) q (subScalars P.U c) P.x P.list
    (sub_atlas a (pre f P.U)) (sub_atlas b P.U) (hf.restrict P.U)
    hp ((P.vanishes_iff D).mpr hi)).mpr
  exact fibre_dimension u M q P.U P.x a (AtMost.mono u q p h inter_subset_left)

theorem dimension_fibre :
    AtMost u q p (moduleSupport M) ↔ AtMost u q p (moduleSupport M ∩ Fiber f p) := by
  let _ := P.U.isOpen.locallyCompactSpace
  let _ := (pre f P.U).isOpen.locallyCompactSpace
  refine ⟨fun h => AtMost.mono u q p h inter_subset_left,fun h => ?_⟩
  apply dimension_of_open u M q P.U P.x
  exact (Adic.on_support_fibre (openLift u P.U) (localSource (f := f) M P.U) q (subScalars P.U c) P.x P.list
    (sub_atlas a (pre f P.U)) (sub_atlas b P.U) (hf.restrict P.U)
    hp ((P.vanishes_iff D).mpr hi)).mpr (fibre_dimension u M q P.U P.x a h)

omit hp hi in
theorem on_support :
    AtMost u q p (moduleSupport M) ↔ AtMost u q p (moduleSupport M ∩ Fiber f p) :=
  dimension_fibre u M q c p _ a b hf (coordinates_closed D b p) le_rfl

omit hp hi in
theorem same_fibre (h : ProperSupport f N)
    (e : moduleSupport M ∩ Fiber f p = moduleSupport N ∩ Fiber f p) :
    AtMost u q p (moduleSupport M) ↔ AtMost u q p (moduleSupport N) := by
  rw [on_support u M q c p a b hf,on_support u N q c p a b h,e]

end Oka.Grauert.LocalAdic
