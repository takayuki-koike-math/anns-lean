module

public import ANNSUedaBridge.ExteriorReflectionGerm

/-! # ANNS III.3.11. The extension is nonvanishing and preserves the two sides. -/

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

theorem OuterBranch.inner (a : OuterBranch G r) (m : r⁻¹ < ‖z‖) (l : ‖z‖ < 1) :
    0 < ‖extendOuter G z‖ ∧ ‖extendOuter G z‖ < 1 := by
  have v := a.side _ (inner_reflect a.width m l)
  rw [extend_outer_in G l,reflectPoint_norm]
  exact ⟨inv_pos.mpr (zero_lt_one.trans v),inv_lt_one_of_one_lt₀ v⟩

theorem OuterBranch.outer (a : OuterBranch G r) (m : 1 < ‖z‖) (l : ‖z‖ < r) :
    1 < ‖extendOuter G z‖ := by
  rw [extend_outer_eq G m.le]
  exact a.side _ ⟨m,l⟩

theorem on_rim (b : Collar.Extends g G) (m : ‖z‖ = 1) : ‖extendOuter G z‖ = 1 := by
  let u : Circle := ⟨z,mem_sphere_zero_iff_norm.mpr m⟩
  change ‖extendOuter G u‖ = 1
  rw [(extend_outer_extends b).agrees,Circle.norm_coe]

theorem OuterBranch.no_zero (a : OuterBranch G r) (b : Collar.Extends g G)
    (l : z ∈ annulus r⁻¹ r) : extendOuter G z ≠ 0 := by
  apply norm_pos_iff.mp
  rcases lt_trichotomy ‖z‖ 1 with u|u|u
  · exact (a.inner l.1 u).1
  · rw [on_rim b u];exact zero_lt_one
  · exact zero_lt_one.trans (a.outer u l.2)

end CircleKAM
end
end ANNS.ChapterIII.Dynamics
