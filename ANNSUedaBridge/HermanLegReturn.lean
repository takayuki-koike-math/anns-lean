module

public import ANNSUedaBridge.HermanLegCoordinates

/-! # ANNS III.3.11. Reversing one elementary return at each reduced point. -/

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
variable {D A M d s t r u v R : ℝ} {V W : CircleDeg1Liftˣ} {F G J K B : ℂ → ℂ}
  {z w x y a b : ℂ} {p q i j n k m : ℕ} {e : ℤ}
structure OrbitReturn (F G K : ℂ → ℂ) (t u : ℝ) : Prop where
  start : ∀ z, withinUnit z → z ∈ band t → K z ∈ band u
  step : ∀ z, withinUnit z → z ∈ band t → F z ∈ band t →
    ∃ k : ℕ, (k:ℤ) = ⌊(F z).re⌋ ∧ Leg G u (K (reduceUnit (F z))) (K z+1) k

theorem OrbitReturn.one_step (a : OrbitReturn F G K t u) (b : BandLift V F s)
    (l : t ≤ s) (h : z ∈ band t) (d : F z ∈ band t) :
    ∃ k : ℕ, (k:ℤ) + ⌊z.re⌋ = ⌊(F z).re⌋ ∧
      Leg G u (K (reduceUnit (F z))) (K (reduceUnit z)+1) k := by
  have v := band_mono l h
  have j : F (reduceUnit z) ∈ band t := by
    have p := b.reduce v
    have e := congrArg im p
    rw [add_im,intCast_im,add_zero] at e
    change |(F (reduceUnit z)).im| ≤ t
    rw [e]
    exact d
  obtain ⟨k,q,m⟩ := a.step _ (reduceUnit_unit _) (reduceUnit_band h) j
  obtain ⟨y,g⟩ := b.reduce_map v
  rw [y] at m
  exact ⟨k,by rw [q,g],m⟩
end Herman
end
end ANNS.ChapterIII.Dynamics
