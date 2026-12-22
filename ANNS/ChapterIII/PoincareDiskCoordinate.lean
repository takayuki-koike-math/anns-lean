module

public import ANNS.ChapterIII.PoincareDiskInvariant
public import ANNS.ChapterIII.PlaneAndDisk
public import ANNS.ChapterIII.ThreeCoefficients
public import ANNS.ChapterIII.CurveChart
public import ANNS.ChapterIII.AtlasIsomorphisms

/-! # ANNS v1.2 p.516. The invariant squared length in the disk atlas -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6400
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 260000

open Set Filter
open scoped Topology Classical ComplexConjugate
namespace ANNS.ChapterIII.ComplexGeometry.PoincareDescent

open ANNS.ChapterIII.Uniformization (unit inside center flip flip_zero flip_self flip_flip
  flip_mem flip_analytic denominator)

open ComplexTangent Atlas Tangent FubiniStudy
open Hypersurface (plane)


variable {f g : disk → disk}

def vector (f : disk → disk) : H 1 → H 1 := diskChart ∘ f ∘ diskChart.symm

def scalar (f : disk → disk) : ℂ → ℂ := plane ∘ vector f ∘ plane.symm

theorem vector_value (f : disk → disk) (x : disk) :
    vector f (diskChart x) = diskChart (f x) := by
  unfold vector
  simp only [Function.comp_apply,diskChart.left_inv (disk_source x)]

theorem scalar_value (f : disk → disk) (x : disk) :
    scalar f x.val = (f x).val :=
  congrArg plane (vector_value f x)

theorem scalar_maps (f : disk → disk) : MapsTo (scalar f) unit unit := by
  intro z hz
  rw [scalar_value f ⟨z,inside.mp hz⟩]
  exact inside.mpr (f _).property

theorem vector_analytic (hf : diskAtlas.Regular diskAtlas f) (x : disk) :
    AnalyticAt ℂ (vector f) (diskChart x) := (hf x).2

theorem scalar_analytic (hf : diskAtlas.Regular diskAtlas f) : AnalyticOnNhd ℂ (scalar f) unit :=
  fun z hz ↦ (plane.analyticAt _).comp
    (show AnalyticAt ℂ (vector f ∘ plane.symm) z from
      (show AnalyticAt ℂ (vector f) (plane.symm z) from
        vector_analytic hf ⟨z,inside.mp hz⟩).comp (plane.symm.analyticAt z))

theorem scalar_deriv (hf : diskAtlas.Regular diskAtlas f) (x : disk) :
    deriv (scalar f) x.val =
    fderiv ℂ (vector f) (diskChart x) (Pi.single 0 1) 0 := by
  have ha : AnalyticAt ℂ (vector f) (plane.symm x.val) := vector_analytic hf x
  have hd := (plane.toContinuousLinearMap.hasFDerivAt.comp x.val
    (ha.differentiableAt.hasFDerivAt.comp x.val
      plane.symm.toContinuousLinearMap.hasFDerivAt)).hasDerivAt
  change HasDerivAt (scalar f) (fderiv ℂ (vector f) (diskChart x) (plane.symm 1) 0) _ at hd
  have e : plane.symm 1 = Pi.single (0 : Fin 1) (1:ℂ) := by
    ext i
    fin_cases i
    simp [Hypersurface.plane_symm]
  rw [hd.deriv,e]

theorem disk_invariant (e : diskAtlas.Biholo diskAtlas) (x : disk) :
    coefficient (-1) 2 (diskChart x) =
      ‖fderiv ℂ (vector e.e) (diskChart x) (Pi.single 0 1) 0‖ ^ 2 *
      coefficient (-1) 2 (diskChart (e.e x)) := by
  have hi : LeftInvOn (scalar e.e.symm) (scalar e.e) unit := by
    intro z hz
    change scalar e.e.symm (scalar e.e (⟨z,inside.mp hz⟩ : disk).val) = z
    rw [scalar_value,scalar_value,Equiv.symm_apply_apply]
  have he := derivative_eq (scalar_analytic e.hol) (scalar_maps _)
    (scalar_analytic e.inv) (scalar_maps _) hi (show x.val ∈ unit from inside.mpr x.property)
  rw [scalar_value] at he
  rw [poincare_coeff,poincare_coeff,← scalar_deriv e.hol]
  change 2 / gap x.val ^ 2 = ‖deriv (scalar e.e) x.val‖ ^ 2 * (2 / gap (e.e x).val ^ 2)
  have ha := (gap_pos (inside.mpr x.property)).ne'
  have hb := (gap_pos (inside.mpr (e.e x).property)).ne'
  field_simp
  rw [← he]
  ring

end ANNS.ChapterIII.ComplexGeometry.PoincareDescent
