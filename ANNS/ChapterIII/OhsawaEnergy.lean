module

public import ANNS.ChapterIII.OhsawaPowerSize

/-! # ANNS III.2.194. Measuring top forms and their errors in an arbitrary holomorphic frame. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2820000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Ohsawa

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5500
open ComplexTangent ComplexGeometry Filter Set Function
open scoped Topology ContDiff Manifold ComplexOrder ComplexConjugate
open HolBundle HolBundle.Presentation Bidegree Bidegree.WithFrame
open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped TensorProduct Bundle InnerProductSpace LinearPMap
open Hodge MeasureTheory HodgeVolume GraphCore L2Existence
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {x y : X} {n p q r : ℕ}
open KodairaEmbedding Plurisubharmonic Plurisubharmonic.Strict
variable {b : A.Pure n} {ψ : X → ℝ} {c : ℝ} {K : Set X} {W U : Opens X}
variable {L N R : HolBundle.Object A 1} (F : L.data.Frame U) (G : N.data.Frame U)
local notation "I₀" => HolBundle.Line.trivial A
local notation "E" => HolBundle.Line.power L
variable (g : Fundamental.Metric b) (h : L.data.Metric) (k : N.data.Metric)

def coeff (b : A.Pure n) (v : L.data.Form U p q) (x : X) : Alg n :=
  readForm F v ⟨n,b.coord x⟩ (b.admitted x) x

theorem coeff_convert (v : L.data.Form U p q) (hx : x ∈ U) :
    coeff G b (convertForm F G v) x = coeff F b v x :=
  convert_point F G v _ _ (b.mem x) hx

def energy (v : L.data.Form U p q) (x : X) : ℝ :=
  (metricGram (g.val x) (coeff F b v x) (coeff F b v x)).re

theorem energy_convert (v : L.data.Form U p q) (hx : x ∈ U) :
    energy G g (convertForm F G v) x = energy F g v x := by
  rw [energy,energy,coeff_convert F G _ hx]

theorem point_frame (v : Tests L.data p q) (hx : x ∈ U) :
    (Hodge.point g h v.val v.val x).re =
      size L h F x * energy F g (onOpen U (testAsForm v)) x := by
  let a := (inFrame F ⟨n,b.coord x⟩ (b.admitted x)).val
  let d : L.data.Inside ⊤ := ⟨a,le_top⟩
  have ha : x ∈ a.base := ⟨b.mem x,hx⟩
  let z : a.domain := ⟨_,a.to_domain ha⟩
  have he : (a.baseMetric g).m z = g.val x := by
    change baseEntries g (b.coord x) (b.coord x x) = _
    rw [baseEntries_eq,b.matrix_self]
  have e : evalM z 1 (h.M a) 0 0 = (size L h F x : ℂ) := by
    rw [metric_weight_entry,show a.e.symm z = x from a.e.left_inv (a.source ha),Metric.weight,
      neg_neg,Real.exp_log (h.lengthSq_pos a ha)]
    rfl
  have f : coeff F b (onOpen U (testAsForm v)) x = values v.val d z 0 := by
    rw [coeff,readForm,onOpen,Form.point_restrict _ a le_top ha hx,Form.point_eq _ a le_top ha]
    rfl
  rw [point_chart g h v.val v.val d ha,pointPair,he,fiber,Fin.sum_univ_one,Fin.sum_univ_one,
    e,Complex.re_ofReal_mul,energy,f]

end ANNS.ChapterIII.Ohsawa
