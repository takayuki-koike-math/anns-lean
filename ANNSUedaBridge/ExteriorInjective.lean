module

public import ANNSUedaBridge.ExteriorReflectionSides

/-! # ANNS III.3.11. Univalence survives reflection across the unit circle. -/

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

theorem OuterBranch.inner_iff (a : OuterBranch G r) (b : Collar.Extends g G)
    (l : z ∈ annulus r⁻¹ r) : ‖extendOuter G z‖ < 1 ↔ ‖z‖ < 1 := by
  constructor
  · intro t
    rcases lt_trichotomy ‖z‖ 1 with u|u|u
    · exact u
    · exact (t.ne (on_rim b u)).elim
    · exact (t.not_ge (a.outer u l.2).le).elim
  · exact fun u => (a.inner l.1 u).2

theorem OuterBranch.outer_iff (a : OuterBranch G r) (b : Collar.Extends g G)
    (l : z ∈ annulus r⁻¹ r) : 1 < ‖extendOuter G z‖ ↔ 1 < ‖z‖ := by
  constructor
  · intro t
    rcases lt_trichotomy ‖z‖ 1 with u|u|u
    · exact (t.not_ge (a.inner l.1 u).2.le).elim
    · exact (t.ne (on_rim b u).symm).elim
    · exact u
  · exact fun u => a.outer u l.2

theorem OuterBranch.reflected_inj (a : OuterBranch G r) (b : Collar.Extends g G) :
    InjOn (extendOuter G) (annulus r⁻¹ r) := by
  intro z hz w hw e
  have i : ‖z‖ < 1 ↔ ‖w‖ < 1 := by rw [← a.inner_iff b hz,← a.inner_iff b hw,e]
  have j : 1 < ‖z‖ ↔ 1 < ‖w‖ := by rw [← a.outer_iff b hz,← a.outer_iff b hw,e]
  rcases lt_trichotomy ‖z‖ 1 with l|l|l
  · rw [extend_outer_in G l,extend_outer_in G (i.mp l)] at e
    exact reflectPoint_injective (a.inj (inner_reflect a.width hz.1 l)
      (inner_reflect a.width hw.1 (i.mp l)) (reflectPoint_injective e))
  · have m : ‖w‖ = 1 := le_antisymm (not_lt.mp (fun p => l.not_gt (j.mpr p)))
      (not_lt.mp (fun p => l.not_lt (i.mpr p)))
    let x : Circle := ⟨z,mem_sphere_zero_iff_norm.mpr l⟩
    let y : Circle := ⟨w,mem_sphere_zero_iff_norm.mpr m⟩
    have b' := extend_outer_extends b
    have t : g x = g y := Subtype.ext ((b'.agrees x).symm.trans (e.trans (b'.agrees y)))
    exact congrArg (fun u : Circle => (u:ℂ)) (g.injective t)
  · rw [extend_outer_eq G l.le,extend_outer_eq G (j.mp l).le] at e
    exact a.inj ⟨l,hz.2⟩ ⟨j.mp l,hw.2⟩ e

end CircleKAM
end
end ANNS.ChapterIII.Dynamics
