module

public import ANNSUedaBridge.HermanLegInteger

/-! # ANNS III.3.11. Local transition identities used to carry a loop across the cut. -/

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
structure OrbitChart (A : ℝ) (F G K : ℂ → ℂ) : Prop where
  long : 1 < A
  drift : ∀ z, withinUnit z → z ∈ band 2 → ‖F z-(z+A)‖ ≤ 1/1000
  height : ∀ z : ℂ, z.re ∈ Icc 0 (A+1/1000) → z ∈ band 2 →
    |(K z).im| ≤ shrink A * |z.im|
  flat : ∀ z : ℂ, 0 ≤ z.re → z.re+1 ≤ A+1/1000 → z ∈ band 2 → G (K z) = K (z+1)
  seam : ∀ z, withinUnit z → z ∈ band 2 → F z ∈ band 2 → (F z).re < 1 →
    K (F z) = K z+1
  turn : ∀ z, withinUnit z → z ∈ band 2 → F z ∈ band 2 → 1 ≤ (F z).re →
    G (K (F z-1)) = K z+1

theorem OrbitChart.start (c : OrbitChart A F G K) (l : t ≤ 2)
    (h : z.re ∈ Icc 0 (A+1/1000)) (y : z ∈ band t) : K z ∈ band (shrink A * t) :=
  (c.height z h (band_mono l y)).trans (mul_le_mul_of_nonneg_left y (shrink_pos c.long).le)

theorem OrbitChart.beginAt (c : OrbitChart A F G K) (l : t ≤ 2)
    (h : withinUnit z) (y : z ∈ band t) : K z ∈ band (shrink A * t) :=
  c.start l ⟨h.1,by linarith [h.2,c.long]⟩ y

theorem OrbitChart.limits (c : OrbitChart A F G K) (h : withinUnit z) (y : z ∈ band 2) :
    0 < (F z).re ∧ (F z).re - 1 ≤ A+1/1000 := by
  have u := (abs_re_le_norm _).trans (c.drift z h y)
  rw [sub_re,add_re,ofReal_re] at u
  constructor <;> linarith [abs_le.mp u,h.1,h.2,c.long]
end Herman
end
end ANNS.ChapterIII.Dynamics
