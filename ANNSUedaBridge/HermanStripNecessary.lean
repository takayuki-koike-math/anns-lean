module

public import ANNSUedaBridge.HermanStripTransport

/-! # ANNS III.3.11. An analytic conjugacy keeps a common strip inside every strip of holomorphy. -/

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
namespace Herman
open CircleKAM CircleDeg1Lift Complex
variable {θ r R s t x y : ℝ} {V L : CircleDeg1Liftˣ} {F G : ℂ → ℂ}
  {z w : ℂ} {n m : ℕ}
variable {H J : ℂ → ℂ}

theorem traps_of_rotation (k : RotationConjugate V θ) (p : 0 < R)
    (hol : DifferentiableOn ℂ F (strip R))
    (e : ∀ x : ℝ, F x = ((V:CircleDeg1Lift) x:ℂ)) :
    ∃ t : ℝ, Traps V F t R := by
  obtain ⟨L,h,j,c⟩ := k
  obtain ⟨_,H,a⟩ := exists_band h
  obtain ⟨_,J,b⟩ := exists_band (V:=L⁻¹) j
  obtain ⟨s,q,m,r⟩ := a.push p hol e c
  obtain ⟨t,o,u,v⟩ := a.back b q
  have z (x : ℂ) (hx : x ∈ band t) (n : ℕ) : ∃ w ∈ band s, F^[n] x = H w := by
    induction n with
    | zero => exact ⟨_,u hx,(v _ hx).symm⟩
    | succ n ih =>
      obtain ⟨w,l,d⟩ := ih
      exact ⟨_,shifted l θ,by rw [iterate_succ_apply',d,r w l]⟩
  refine ⟨t,o,p,e,hol,?_⟩
  intro n y hy
  obtain ⟨w,l,d⟩ := z y (show |y.im| < t from hy).le n
  rw [d]
  exact m l

theorem trapping_iff (p : 0 < R)
    (hol : DifferentiableOn ℂ F (strip R))
    (e : ∀ x : ℝ, F x = ((V:CircleDeg1Lift) x:ℂ)) :
    (∃ t : ℝ, Traps V F t R) ↔ RotationConjugate V (V:CircleDeg1Lift).translationNumber :=
  ⟨fun ⟨_,a⟩ => a.conjugate,fun k => traps_of_rotation k p hol e⟩

end Herman
end
end ANNS.ChapterIII.Dynamics
