module

public import ANNSUedaBridge.ExternalOrbit

/-! # ANNS III.3.11. From invariant exterior circles to local boundedness of all the iterates. -/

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

theorem confinement_of_exterior (hh : Perez.Exterior K h) (hk : IsCompact K)
    (hz : 0 ∈ K) (iv : MapsTo f K K) (b : K ⊆ ball 0 R)
    (p : 1 < t) (v : ∀ z : ℂ, 1 < ‖z‖ → ‖z‖ < t →
      ∀ n : ℕ, f^[n] (h z) ∈ ball 0 R) :
    ∃ δ : ℝ, 0 < δ ∧ Transfer.Confined f δ R := by
  obtain ⟨δ,q,u⟩ := hh.lemma_3_21_ii hk ⟨0,hz⟩ (sub_pos.mpr p)
  refine ⟨δ,q,?_⟩
  intro n z a
  by_cases j : z ∈ K
  · exact b ((iv.iterate n) j)
  have y := (infDist_le_dist_of_mem hz : infDist z K ≤ dist z 0).trans_lt (mem_ball.mp a)
  obtain ⟨i,l⟩ := u z j y
  have w := v _ i (by linarith) n
  rwa [h.right_inv (show z ∈ h.target by rwa [hh.target])] at w

/-- The transfer from the external circle map is local in the complement of K.
K need not be a disk or have locally connected boundary. -/
theorem RotationConjugate.confined (a : RotationConjugate V θ)
    (πg : ∀ x : ℝ, g (point x) = point ((V:CircleDeg1Lift) x))
    (bg : Collar.Extends g G) (hh : Perez.Exterior K h)
    (hk : IsCompact K) (hz : 0 ∈ K) (iv : MapsTo f K K) (b : K ⊆ ball 0 R)
    (p : 1 < r) (eq : ∀ z : ℂ, 1 < ‖z‖ → ‖z‖ < r → f (h z) = h (G z)) :
    ∃ δ : ℝ, 0 < δ ∧ Transfer.Confined f δ R := by
  obtain ⟨k,H,J,d,d',e,j,l⟩ := a.extensions πg
  obtain ⟨u,q,w⟩ := hh.outer_collar isOpen_ball b
  obtain ⟨t,m,v⟩ := orbit_all (h:=h) (f:=f) (R:=R) bg d d' e j l (lt_min p q)
    (fun z hz hu => ⟨w z hz (lt_min_iff.mp hu).2,eq z hz (lt_min_iff.mp hu).1⟩)
  exact confinement_of_exterior hh hk hz iv b m v

end CircleKAM
end
end ANNS.ChapterIII.Dynamics
