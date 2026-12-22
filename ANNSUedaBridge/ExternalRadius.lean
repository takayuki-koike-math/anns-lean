module

public import ANNSUedaBridge.ExternalAnnulus

/-! # ANNS III.3.11. One rotation annulus and its inverse image. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace CircleKAM
open Complex
variable {θ r s t u R δ ε : ℝ} {n : ℕ} {z w : ℂ}
variable {K : Set ℂ} {h : OpenPartialHomeomorph ℂ ℂ}
variable {f G H J : ℂ → ℂ} {g k : Circle ≃ₜ Circle} {L V : CircleDeg1Liftˣ}
variable {μ : Circle}

/-- A single annulus in the rotation coordinate suffices for all iterate numbers. -/
theorem orbit_param (b : Collar.Extends g G)
    (d : PreservesUnitOrientation k) (e : Collar.Extends k H) (j : Collar.Extends k.symm J)
    (l : ∀ z, g (k z) = k (μ * z)) (p : 1 < r) :
    ∃ s : ℝ, 1 < s ∧ ∀ z : ℂ, 1 < ‖z‖ → ‖z‖ < s →
      1 < ‖H z‖ ∧ ‖H z‖ < r ∧ G (H z) = H (μ*z) := by
  obtain ⟨u,q,v⟩ := outside_range d e j p
  obtain ⟨w,t,m⟩ := outside_local (P:=fun z => G (H z) = H (μ*z))
    (b.conjugate e μ l)
  refine ⟨min u w,lt_min q t,?_⟩
  intro z a h
  obtain ⟨o,x⟩ := lt_min_iff.mp h
  exact ⟨(v z a o).1,(v z a o).2,m z a x⟩

theorem orbit_preimage (d : PreservesUnitOrientation k.symm) (e : Collar.Extends k H)
    (j : Collar.Extends k.symm J) (p : 1 < s) :
    ∃ t : ℝ, 1 < t ∧ ∀ z : ℂ, 1 < ‖z‖ → ‖z‖ < t →
      1 < ‖J z‖ ∧ ‖J z‖ < s ∧ H (J z) = z := by
  obtain ⟨u,q,v⟩ := outside_range (k:=k.symm) d j e p
  obtain ⟨w,t,m⟩ := outside_local (P:=fun z => H (J z) = z)
    (fun z => Collar.Extends.inverse (g:=k.symm) j e z)
  refine ⟨min u w,lt_min q t,?_⟩
  intro z a h
  obtain ⟨o,x⟩ := lt_min_iff.mp h
  exact ⟨(v z a o).1,(v z a o).2,m z a x⟩

end CircleKAM
end
end ANNS.ChapterIII.Dynamics
