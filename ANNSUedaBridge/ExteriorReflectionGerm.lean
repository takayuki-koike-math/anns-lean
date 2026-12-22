module

public import ANNSUedaBridge.ExteriorReflection

/-! # ANNS III.3.11. Two-sided extension retaining the full one-sided radius. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace CircleKAM
open Complex ANNS.AnnularCauchy
open scoped ComplexConjugate
variable {θ r s t u R δ ε : ℝ} {n : ℕ} {z w : ℂ}
variable {K : Set ℂ} {h : OpenPartialHomeomorph ℂ ℂ}
variable {f G H J : ℂ → ℂ} {g k : Circle ≃ₜ Circle} {L V : CircleDeg1Liftˣ}
variable {μ : Circle}

def extendOuter (G : ℂ → ℂ) (z : ℂ) :=
  if ‖z‖ < 1 then Reflection.mirror G z else G z

theorem extend_outer_eq (G : ℂ → ℂ) (a : 1 ≤ ‖z‖) : extendOuter G z = G z :=
  ite_eq_right a.not_gt

theorem extend_outer_in (G : ℂ → ℂ) (a : ‖z‖ < 1) :
    extendOuter G z = reflectPoint (G (reflectPoint z)) :=
  (show extendOuter G z = Reflection.mirror G z from ite_eq_left a).trans (mirror_point G z)

theorem extend_outer_extends (a : Collar.Extends g G) :
    Collar.Extends g (extendOuter G) := by
  refine ⟨?_,fun z => (extend_outer_eq G (Circle.norm_coe z).ge).trans (a.agrees z)⟩
  intro z
  apply (a.hol z).congr
  filter_upwards [a.unique (mirror_extends a) z] with w hw
  rw [extendOuter,← hw,ite_self]

theorem inner_reflect (h : 1 < r) (m : r⁻¹ < ‖z‖) (l : ‖z‖ < 1) :
    reflectPoint z ∈ annulus 1 r := by
  have p := zero_lt_one.trans h
  have v := (inv_pos.mpr p).trans m
  rw [annulus,mem_ofPred_eq,reflectPoint_norm]
  exact ⟨(one_lt_inv₀ v).mpr l,(inv_lt_comm₀ v p).mpr m⟩

theorem OuterBranch.reflected_hol (a : OuterBranch G r) (b : Collar.Extends g G) :
    AnalyticOnNhd ℂ (extendOuter G) (annulus r⁻¹ r) := by
  intro z hz
  rcases lt_trichotomy ‖z‖ 1 with l|l|l
  · have p := inner_reflect a.width hz.1 l
    have u : z ≠ 0 := norm_ne_zero_iff.mp
      ((inv_pos.mpr (zero_lt_one.trans a.width)).trans hz.1).ne'
    have v : G (reflectPoint z) ≠ 0 := norm_ne_zero_iff.mp (zero_lt_one.trans (a.side _ p)).ne'
    apply (mirror_analytic (a.hol _ p) u v).congr
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds l)] with w hw
    exact (ite_eq_left hw : extendOuter G w = _).symm
  · exact (extend_outer_extends b).hol ⟨z,mem_sphere_zero_iff_norm.mpr l⟩
  · apply (a.hol z ⟨l,hz.2⟩).congr
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds l)] with w hw
    exact (extend_outer_eq G hw.le).symm

end CircleKAM
end
end ANNS.ChapterIII.Dynamics
