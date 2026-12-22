module

public import ANNS.ChapterIII.FiberCechInjection
public import ANNS.ChapterIII.FiberPrimitiveCriterion
public import ANNS.ChapterIII.UedaSectionNorms
public import ANNS.ChapterII.RingedEffective

/-! # ANNS III.2.206–209. Descent of the actual coefficient line sheaves from unitary transitions -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2250000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.FiberExpansion.Twist

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6400
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open Descent Descent.Frame OrderedCech OrderedCech.Comparison
open Set Function
open scoped Topology
attribute [local instance] OrderedCech.has_ext
open ComplexGeometry ComplexGeometry.AnalyticGeometry
open Potentials.FlatLines
open ANNS.ChapterIII.UedaEstimate.Cech
open UedaEstimate UedaEstimate.Bundle
variable {X : TopCat.{0}} {I : Type} {U : I → Opens X}
variable (B : ComplexGeometry.Atlas X) {a : Edges U Torus}
variable {M : Modules.Mod B.object.space.toRingedSpace}
variable (b : ∀ i, Frame M (U i))

theorem recover {Y : RingedSpace.{0}} (L : Descent.Atlas Y) :
    L.framed.a = L.a := by
  funext t
  obtain ⟨i,j,rfl⟩ : ∃ i j, t = ![i,j] := ⟨t 0,t 1,by funext l;fin_cases l <;> rfl⟩
  let Z := meet L.U ![i,j]
  have hi : Z ≤ L.U i := fun _ hx => hx 0
  have hj : Z ≤ L.U j := fun _ hx => hx 1
  have h : edge (units Y).obj L.U L.a i j hi hj = L.a ![i,j] := res_id _ _
  apply (unitSection Y Z).injective
  apply Additive.toMul.injective
  apply Units.ext
  exact (L.coeff_g i j hi hj).trans (congrArg (fun z => (unitSection Y Z z).toMul.val) h)

variable (hu : iSup U = ⊤) (ha : Closed a)

def glue : Descent.Atlas B.object.space.toRingedSpace where
  I := I
  U := U
  total := hu
  a := cm U (inclusion B.object) 1 a
  closed := by rw [d_cm,show d (loc B.object) U 1 a = 0 from ha,map_zero]

abbrev sheaf := (glue B hu ha).moduleSheaf
abbrev frames (i : I) : Frame (sheaf B hu ha) (U i) := (glue B hu ha).basis i

theorem presented : Presents (R := B.object) (frames B hu ha) hu a :=
  (recover (glue B hu ha)).symm

theorem invertible : Modules.Invertible (sheaf B hu ha) := (glue B hu ha).invertible

theorem picard :
    lineClass (sheaf B hu ha) (invertible B hu ha) = sheafI B.object (classOf hu a ha) :=
  (presentation_picard (R := B.object) (frames B hu ha) hu (presented B hu ha)
    (invertible B hu ha)).symm

abbrev power (n : ℤ) := sheaf B hu (closed_power ha (-n))

theorem power_class (n : ℤ) :
    lineClass (power B hu ha n) (invertible B hu (closed_power ha (-n))) =
      (-n) • sheafI B.object (classOf hu a ha) := by
  refine (picard B hu (closed_power ha (-n))).trans ?_
  rw [class_power,map_zsmul]

abbrev HOne (n : ℤ) := CechOne.HOne (power B hu ha n)

end ANNS.ChapterIII.FiberExpansion.Twist


