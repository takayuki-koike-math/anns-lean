module

public import ANNSUedaBridge.HermanTraceTransport

/-! # ANNS III.3.11. All complex iterates are confined on a thinner strip. -/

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
open scoped ComplexConjugate
variable {θ D s t u r R ε : ℝ} {V W : CircleDeg1Liftˣ} {F G H J : ℂ → ℂ}
  {z w : ℂ} {x : ℝ} {g : Circle ≃ₜ Circle} {μ : Circle} {ℓ : Circle → Circle} {S : Set ℂ}
theorem BandLift.traps_of_trace (a : BandLift V F r) (p : Surjective ℓ)
    (c : ∀ z, unitCircleHomeomorph V (ℓ z) = ℓ (μ*z))
    (v : Welding.HolomorphicTrace ℓ) : ∃ t, Traps V F t r := by
  obtain ⟨H,f,j⟩ := v
  have e : Collar.Extends ℓ H := ⟨f,j⟩
  obtain ⟨G,b⟩ := Collar.extend (g:=unitCircleHomeomorph V) (f:=(V:CircleDeg1Lift))
    (fun x => by
      have t := (a.hol _ (real_mem a.pos.le x)).re_ofReal
      simp only [a.axis,ofReal_re] at t
      exact t) (fun x => (point_map V x).symm)
  obtain ⟨s,l,u,k⟩ := a.exp_agrees b
  obtain ⟨U,i,t,o⟩ := invariant_subcollar b e p c (strip_collar l)
  obtain ⟨δ,d,y⟩ := turn_neighborhood o
  have m : MapsTo F (CircleKAM.turn ⁻¹' U) (CircleKAM.turn ⁻¹' U) := by
    intro z z₀
    have x : z ∈ strip s := turn_strip_mem (t z₀)
    rw [mem_preimage,k _ (show |z.im| < s from x).le]
    exact i z₀
  refine ⟨δ,d,a.pos,a.axis,a.diff,?_⟩
  intro n z h
  have q := m.iterate n (show z ∈ CircleKAM.turn ⁻¹' U from y (show |z.im| < δ from h).le)
  exact lt_of_lt_of_le (show |(F^[n] z).im| < s from turn_strip_mem (t q)) u
end Herman
end
end ANNS.ChapterIII.Dynamics
