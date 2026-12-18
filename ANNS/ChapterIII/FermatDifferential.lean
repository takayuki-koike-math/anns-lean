module

public import ANNS.ChapterIII.FermatEquation
public import ANNS.ChapterIII.CoordinatePartial

/-! # ANNS III.2.53. The two affine partial derivatives cannot both vanish on the curve -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

open ANNS.Projective Atlas ProjectiveAtlas
open scoped LinearAlgebra.Projectivization

namespace Fermat

open OneOne (e)

theorem hol (z : H 2) : AnalyticAt ℂ equation z :=
  ((((ContinuousLinearMap.proj 0 : H 2 →L[ℂ] ℂ).analyticAt z).pow 3).add
    (((ContinuousLinearMap.proj 1 : H 2 →L[ℂ] ℂ).analyticAt z).pow 3)).add analyticAt_const

theorem derivative (z v : H 2) :
    fderiv ℂ equation z v = 3 * z 0 ^ 2 * v 0 + 3 * z 1 ^ 2 * v 1 := by
  let L := fun j ↦ (ContinuousLinearMap.proj j : H 2 →L[ℂ] ℂ)
  have hd := (((L 0).hasFDerivAt.pow 3).add ((L 1).hasFDerivAt.pow 3)).add_const (1 : ℂ)
    (x := z)
  rw [show fderiv ℂ equation z = _ from hd.fderiv,add_apply,smul_apply,smul_apply]
  simp only [L,ContinuousLinearMap.proj_apply,nsmul_eq_mul,smul_eq_mul]
  norm_num

theorem partial_derivative (z : H 2) (j : Fin 2) :
    Polydisc.coordD j equation z = 3 * z j ^ 2 := by
  rw [Polydisc.coordD,derivative]
  fin_cases j <;> simp [e]

theorem independent {z : H 2} (hz : equation z = 0) :
    (fderiv ℂ equation z).toLinearMap ≠ 0 := by
  intro h
  have h0 (i : Fin 2) : 3 * z i ^ 2 = 0 :=
    (partial_derivative z i).symm.trans (DFunLike.congr_fun h (e i))
  have hv (i) : z i = 0 := by simpa using h0 i
  simp [equation,hv] at hz

theorem closed : IsClosed curve := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨j,hj⟩ := cover_point x
  have he : equation (ratios (pivot j) x) ≠ 0 := mt (chart_iff j hj).mpr hx
  have hc : ContinuousAt (equation ∘ ratios (pivot j)) x :=
    (hol _).continuousAt.comp ((affine (pivot j)).e.continuousAt hj)
  filter_upwards [hc.eventually_ne he,(affine (pivot j)).e.open_source.eventually_mem hj]
    with y hy ht
  exact mt (chart_iff j ht).mp hy

end Fermat

end ANNS.ChapterIII.ComplexGeometry
