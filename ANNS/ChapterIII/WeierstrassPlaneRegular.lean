module

public import ANNS.ChapterIII.WeierstrassPlaneLift

/-! # ANNS v1.2 p.516. The holomorphic map on the ANNS atlas of the torus -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 5200
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 240000

open Filter Set
open scoped Topology PeriodPair Classical
namespace ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane

variable (L : PeriodPair) {x y z : ℂ}


open ANNS.Projective ANNS.ChapterII ComplexTangent
open scoped LinearAlgebra.Projectivization
open FiberExpansion.Elliptic
open ProjectiveAtlas

abbrev torusAtlas := FiberExpansion.Elliptic.model L.lattice

abbrev window (z : ℂ) := (uniformize L.lattice).chart (project L z)

def center (z : ℂ) := window L z (project L z)

theorem window_mem (z : ℂ) : project L z ∈ (window L z).source :=
  (uniformize L.lattice).mem_chart_source _

theorem window_project (z : ℂ) :
    ⇑(window L z).symm = project L ∘ toPlane :=
  (uniformize L.lattice).liftChart_symm _

theorem window_left (z : ℂ) {p : Torus L} (hp : p ∈ (window L z).source) :
    project L (toPlane (window L z p)) = p := by
  change (project L ∘ toPlane) _ = p
  rw [← window_project L z]
  exact (window L z).left_inv hp

/-- A local inverse to the quotient, centered at the specified representative. -/
def parameter (z : ℂ) (p : Torus L) : ℂ :=
  toPlane (window L z p) - toPlane (center L z) + z

theorem parameter_self (z : ℂ) : parameter L z (project L z) = z := by
  simp [parameter,center]

theorem parameter_good (z : ℂ) : (torusAtlas L).Good (parameter L z) (project L z) := by
  have h : (torusAtlas L).Good (window L z) (project L z) :=
    Atlas.good_chart ((torusAtlas L).admits_chart _) ((torusAtlas L).mem _)
  exact h.postcomp (g := fun v ↦ toPlane v - toPlane (center L z) + z)
    (((toPlane.analyticAt _).sub analyticAt_const).add analyticAt_const)

theorem parameter_project (z : ℂ) {p : Torus L} (hp : p ∈ (window L z).source) :
    project L (parameter L z p) = p := by
  let q := QuotientAddGroup.mk' L.lattice.toAddSubgroup
  have ha : q (toPlane (window L z p)) = p := window_left L z hp
  have hb : q (toPlane (center L z)) = q z := window_left L z (window_mem L z)
  change q (toPlane (window L z p) - toPlane (center L z) + z) = _
  rw [map_add,map_sub,ha,hb,sub_add_cancel]

theorem parameter_chart (z : ℂ) :
    (parameter L z ∘ (window L z).symm) =ᶠ[𝓝 (center L z)]
      fun v ↦ toPlane v - toPlane (center L z) + z := by
  filter_upwards [(window L z).open_target.eventually_mem
    ((window L z).map_source (window_mem L z))] with v hv
  simp only [Function.comp_apply,parameter,(window L z).right_inv hv]

theorem param_regular : (torusAtlas L).Regular (standard 2) (parametrization L) := by
  intro p
  obtain ⟨z,rfl,hz⟩ := representative L p
  have ha := parameter_good L z
  have hu : (torusAtlas L).Good (liftAt L z ∘ parameter L z) (project L z) :=
    ha.postcomp (by rw [parameter_self]; exact liftAt_analytic L hz)
  apply Tautological.mk_regular (n := 2) (ContinuousLinearEquiv.refl ℂ _) hu
  · rw [Function.comp_apply,parameter_self]
    exact liftAt_ne L z
  have ht : ∀ᶠ p in 𝓝 (project L z), liftAt L z (parameter L z p) ∈
      (plane L (parameter L z p)).submodule :=
    ha.continuousAt.eventually (by rw [parameter_self]; exact liftAt_line L hz)
  filter_upwards [ht,(window L z).open_source.eventually_mem (window_mem L z)] with y hy hs
  rw [← parametrization_project,parameter_project L z hs] at hy
  exact hy

end ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane
