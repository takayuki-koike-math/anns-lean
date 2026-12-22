module

public import ANNS.ChapterIII.DivisorSectionNorm
public import ANNS.ChapterIII.DivisorBundleRead
public import ANNS.ChapterIII.BundleBaseChange

/-! # ANNS III.2.139–140. The canonical section in the frame 1/f of an effective Cartier divisor -/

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

open Cartier Cartier.Twist
open Descent.Frame (sec resM)
variable (J : Cartier.Divisor A.object) (hJ : Effective J)


def sectionD : Global (bundle A J) :=
  (bundle A J).data.fromSheaf ⊤ (bundleSection J hJ)

theorem section_value (e : Equation J) (y : e.domain) :
    (bundle A J).data.read e y.val (ev _ y.val (sectionD J hJ)) 0 =
      A.object.value y (coefficient hJ e.defines) := by
  let t := bundleSection J hJ
  have he := divide_value J e le_rfl (resM (T:=⊤) le_top t) y
  rw [divide_res] at he
  have ht : divide J ⊤ t = canonical hJ := LinearEquiv.apply_symm_apply _ _
  rw [ht] at he
  refine he.trans ?_
  apply congrArg (A.object.value y)
  apply Fractions.incl_injective
  rw [coord_mul,coefficient,coord_mul]
  rfl

theorem frame_value (e : Equation J) (y : e.domain) :
    evalFrame _ ((bundle A J).data.localFrame e) y.val (sectionD J hJ) =
      A.object.value y (coefficient hJ e.defines) := by
  change ((bundle A J).data.localFrame e).read y.val _ 0 = _
  rw [(bundle A J).data.read_localFrame (i:=e) y.property]
  exact section_value J hJ e y

theorem zero_set (x : X) :
    ev _ x (sectionD J hJ) = 0 ↔ x ∈ Along.zeros (zeroFamily hJ) := by
  obtain ⟨e,hx⟩ := at_point J x
  let y : e.domain := ⟨x,hx⟩
  rw [← eval_zero_iff _ ((bundle A J).data.localFrame e) hx,
    show evalFrame _ _ x (sectionD J hJ) = _ from frame_value J hJ e y]
  exact (Along.value_zero_iff (zero_associated hJ e.defines) y).symm

theorem nondegenerate_section [T2Space X] [SecondCountableTopology X] :
    nondegenerate (sectionD J hJ) := by
  intro x
  by_contra he
  apply ne_of_regular (zero_regular hJ) x
  apply (Along.interior_zeros A.manifold).mp
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [not_frequently.mp he] with y hy
  exact (zero_set J hJ y).mp (not_not.mp hy)

end ANNS.ChapterIII.ComplexGeometry.DivisorMetric
