module

public import ANNS.ChapterIII.DivisorFrameValue
public import ANNS.ChapterIII.DivisorSignedParts

/-! # ANNS III.2.139–140. Frames defined by quotients of simultaneous numerator and denominator equations -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.DivisorMetric

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open AnalyticGeometry AnalyticGeometry.Integration.Lelong
open Plurisubharmonic Plurisubharmonic.Poles Plurisubharmonic.Representation
open MeasureTheory
open scoped ContDiff Manifold ComplexOrder ComplexConjugate
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
variable {n : ℕ} {Ω : Opens (H n)} {f : H n → ℂ}

open HolBundle HolBundle.Presentation
open KodairaEmbedding (Global ev evalFrame eval_good eval_zero_iff)
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {L : HolBundle.Object A 1}
    (s : Global L) (h : L.data.Metric) (a b : L.data.Display) {x : X}

open Cartier Cartier.Twist Fractions
open Descent.Frame (sec resM)
variable {J E F : Cartier.Divisor A.object} {U : Opens X}

variable (hE : Effective E) (hF : Effective F) (eq : E / F = J)


structure PairFrame (E F : Cartier.Divisor A.object) where
  num : Equation E
  den : Equation F

namespace PairFrame

variable (u v : PairFrame E F)

def domain : Opens X := u.num.domain ⊓ u.den.domain

def atPoint (E F : Cartier.Divisor A.object) (x : X) : PairFrame E F :=
  ⟨(at_point E x).choose,(at_point F x).choose⟩

theorem at_mem (E F : Cartier.Divisor A.object) (x : X) : x ∈ (atPoint E F x).domain :=
  ⟨(at_point E x).choose_spec,(at_point F x).choose_spec⟩

def toEquation : Equation J where
  domain := u.domain
  funit := resUnit (show u.domain ≤ u.num.domain from inf_le_left) u.num.funit /
    resUnit (show u.domain ≤ u.den.domain from inf_le_right) u.den.funit
  defines := by
    rw [Defines,map_div,← eq,map_div]
    exact congrArg₂ (· / ·) (u.num.defines.res _) (u.den.defines.res _)

theorem transition (i : U ≤ u.domain) (j : U ≤ v.domain) :
    Eqn.change (u.toEquation eq).defines (v.toEquation eq).defines i j =
      Eqn.change u.num.defines v.num.defines (i.trans inf_le_left) (j.trans inf_le_left) /
      Eqn.change u.den.defines v.den.defines (i.trans inf_le_right) (j.trans inf_le_right) := by
  apply holUnits_injective A.object U
  rw [Eqn.ratio,map_div (holUnits _ _),Eqn.ratio,Eqn.ratio]
  change resUnit i (_ / _) / resUnit j (_ / _) = _
  rw [map_div,map_div,div_div_div_comm]
  rfl

def ratio (x : X) := valD hE u.num x / valD hF u.den x

theorem ratio_change (i : U ≤ u.domain) (j : U ≤ v.domain) (y : U) :
    ratio hE hF u y.val =
      readD (u.toEquation eq) y.val (basisD (v.toEquation eq) y.val) * ratio hE hF v y.val := by
  rw [basis_read (u.toEquation eq) (v.toEquation eq) i j,transition eq u v i j]
  unfold ratio
  rw [valD_change hE u.num v.num (i.trans inf_le_left) (j.trans inf_le_left) y,
      valD_change hF u.den v.den (i.trans inf_le_right) (j.trans inf_le_right) y,
      mul_div_mul_comm]
  let f := Eqn.change u.num.defines v.num.defines (i.trans inf_le_left) (j.trans inf_le_left)
  let k := Eqn.change u.den.defines v.den.defines (i.trans inf_le_right) (j.trans inf_le_right)
  have he : A.object.value y (f / k).val = A.object.value y f.val / A.object.value y k.val := by
    change (Units.map (A.object.value y).toMonoidHom (f / k)).val =
      (Units.map (A.object.value y).toMonoidHom f).val /
      (Units.map (A.object.value y).toMonoidHom k).val
    rw [map_div,Units.val_div_eq_div_val]
  rw [he]

end PairFrame

end ANNS.ChapterIII.ComplexGeometry.DivisorMetric
