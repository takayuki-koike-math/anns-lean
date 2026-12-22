module

public import ANNSUedaBridge.HermanWallRegion

/-! # ANNS III.3.11. Eliminating the antiholomorphic derivative by pullback. -/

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
open Renormalization Complex
open scoped ComplexConjugate
variable {A M N H R x y s r d u t c L : ℝ} {z w a b : ℂ}
  {U V F G J B K : ℂ → ℂ} {f g h : ℝ → ℂ} {P : ℂ ≃ₜ ℂ}
theorem wall_straighten (p : Slopes N) (l : 1 ≤ A) (s : 0 ≤ d) (j : EdgeJet d 4 M F)
    (h : WallReal d F) (c : RealCorrection A u (wallBar A d F) (wallDz A d F) P)
    (v : P.symm z ∈ wallRegion A d) :
    DifferentiableAt ℂ (wallJoin A d F ∘ P.symm) z := by
  obtain ⟨a,b,g,e⟩ := local_reflect (h.join_mirror A) (p.wall_region l s j v)
    (p.wall_region l s j (wallRegion_conj v))
  rw [compress_unit] at e
  exact c.pullback z _ _ _ g e

def weldZone (A d : ℝ) := {z : ℂ | -1/16 < z.re ∧ z.re-A < 1/16 ∧
    (|z.im| < d-1 ∨ d+2 < |z.im| ∨ z.re-A < -1)}

theorem weldZone_open (A d : ℝ) : IsOpen (weldZone A d) := by
  have k : Continuous (fun z : ℂ => z.re - A) := by fun_prop
  exact (isOpen_lt continuous_const continuous_re).inter
    ((isOpen_lt k continuous_const).inter ((isOpen_lt continuous_im.abs continuous_const).union
      ((isOpen_lt continuous_const continuous_im.abs).union (isOpen_lt k continuous_const))))
end Herman
end
end ANNS.ChapterIII.Dynamics
