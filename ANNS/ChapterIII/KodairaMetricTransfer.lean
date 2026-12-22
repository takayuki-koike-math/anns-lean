module

public import ANNS.ChapterIII.KodairaVeryAmple
public import ANNS.ChapterIII.BundleGlobalFrame
public import ANNS.ChapterIII.WeightCover

/-! # ANNS III.2.136. Transport of displays by a holomorphic isomorphism of line bundles -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Filter Set
open scoped Topology Classical


namespace KodairaEmbedding

open RankDescent Descent ANNS.ChapterII.Ringed.Descent.Frame
open Modules MonoidalCategory HolBundle
open scoped TensorProduct
set_option maxRecDepth 4096
set_option backward.defeqAttrib.useBackward true


open HolBundle.Presentation ANNS.ChapterII.Ringed.BundleSections
open ComplexTangent Bundle Atlas
open scoped CousinData.Vector Bundle
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {r n m : ℕ} {U V T : Opens X}
    {x : X} {ι : Type}


open ANNS.Projective
open scoped LinearAlgebra.Projectivization
open ProjectiveMetric ProjectiveMetric.QuotientLine
open Function
variable (L : HolBundle.Object A 1)
set_option maxHeartbeats 2100000

open Hodge Plurisubharmonic Plurisubharmonic.Strict
open scoped ContDiff ComplexOrder
variable {L} {Y : Type} [TopologicalSpace Y] {B : Atlas Y}
    {M : HolBundle.Object B 1} {F : X → Y}

namespace MetricTransfer


variable {P : HolBundle.Object A 1} (u : P.data.Iso L.data)

def send (d : P.data.Display) : L.data.Display where
  chart := d.chart
  admitted := d.admitted
  T := d.T
  frame := P.data.sendFrame L.data u d.frame rfl
  base := d.base
  source := d.source
  valid := d.valid

theorem send_basis (d : P.data.Display) (hx : x ∈ d.base) :
    (send u d).basisVector x 0 = u.val x (d.basisVector x 0) := by
  rw [Display.basisVector,Display.basisVector,(send u d).frame.column (d.valid hx),
    d.frame.column (d.valid hx)]
  rfl

theorem send_read (d : P.data.Display) (hx : x ∈ d.base) (v : P.V x) :
    (send u d).frame.read x (u.val x v) 0 = d.frame.read x v 0 := by
  conv_lhs =>
    rw [Presentation.Metric.frame_span d hx v,map_smul,← send_basis u d hx,map_smul,
      Pi.smul_apply,Display.basisVector,(send u d).frame.read_write (d.valid hx),
      Pi.single_eq_same,smul_eq_mul,mul_one]

theorem send_change (d a : P.data.Display) (hd : x ∈ d.base) (ha : x ∈ a.base) :
    (send u d).coefficient (send u a) 0 0 x = d.coefficient a 0 0 x := by
  change (send u d).frame.read x ((send u a).basisVector x 0) 0 = _
  rw [send_basis u a ha,send_read u d hd]
  rfl

theorem comp_smooth {r : Y → ℝ} (hr : B.RealCAt ∞ r (F x)) (hf : A.RegularAt B F x) :
    A.RealCAt ∞ (r ∘ F) x := by
  let a := A.chart x
  let d := B.chart (F x)
  have hh : ContDiffAt ℝ ∞ (r ∘ d.e.symm) (a.coord d F (a.e x)) := by
    rw [Chart.coord_at (A.mem x)]
    exact hr
  apply (hh.comp (a.e x) (hf.2.contDiffAt.restrict_scalars ℝ)).congr_of_eventuallyEq
  filter_upwards [(a.e.tendsto_symm (A.mem x)).eventually
    (hf.1.eventually (d.e.eventually_left_inverse (B.mem (F x))))] with z hz
  exact congrArg r hz.symm

end MetricTransfer

end KodairaEmbedding

end ANNS.ChapterIII.ComplexGeometry
