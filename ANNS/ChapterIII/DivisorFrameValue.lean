module

public import ANNS.ChapterIII.DivisorManifoldChart
public import ANNS.ChapterIII.DivisorTransition

/-! # ANNS III.2.139–140. The value of the Cartier frame transition in the associated geometric bundle -/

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


def basisD (u : Equation J) (x : X) := (bundle A J).data.write u x (Pi.single 0 1)

def readD (u : Equation J) (x : X) (v : (bundle A J).V x) :=
  (bundle A J).data.read u x v 0

theorem expand (u : Equation J) (hx : x ∈ u.domain) (v : (bundle A J).V x) :
    v = readD u x v • basisD u x := by
  let P := (bundle A J).data
  let d := P.display (A.chart x) (A.admits_chart x) (P.localFrame u)
  have hm : x ∈ d.base := ⟨A.mem x,hx⟩
  have he := Metric.frame_span d hm v
  change v = (P.localFrame u).read x v 0 • (P.localFrame u).write x (Pi.single 0 1) at he
  rw [P.read_localFrame hx,P.write_localFrame hx] at he
  exact he

theorem basis_read (u v : Equation J) (i : U ≤ u.domain) (j : U ≤ v.domain) (y : U) :
    readD u y.val (basisD v y.val) =
      A.object.value y (Eqn.change u.defines v.defines i j).val := by
  let t := frame (v.defines.res j)
  let z := (bundle A J).data.predicate.ev ((divide J U).symm t) y
  have hz : z = basisD v y.val := by
    have he : readD v y.val z = 1 :=
      (recover_value J v j t y).trans (by unfold t; rw [coord_frame,map_one])
    exact (expand v (j y.property) z).trans (by rw [he,one_smul])
  rw [← hz,Eqn.coeff]
  exact recover_value J u i t y

def valD (hJ : Effective J) (u : Equation J) (x : X) :=
  readD u x (ev _ x (sectionD J hJ))

theorem valD_change (hJ : Effective J) (u v : Equation J)
    (i : U ≤ u.domain) (j : U ≤ v.domain) (y : U) :
    valD hJ u y.val =
      A.object.value y (Eqn.change u.defines v.defines i j).val * valD hJ v y.val := by
  rw [← basis_read]
  unfold valD
  conv_lhs => rw [expand v (j y.property) (ev _ y.val (sectionD J hJ))]
  rw [readD,map_smul,Pi.smul_apply,smul_eq_mul,mul_comm]
  rfl

end ANNS.ChapterIII.ComplexGeometry.DivisorMetric
