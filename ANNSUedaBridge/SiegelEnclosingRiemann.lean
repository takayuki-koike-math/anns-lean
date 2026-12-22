module

public import ANNSUedaBridge.SiegelEnclosingRotation

/-! # ANNS III.3.24. A simply connected invariant domain gives an entire rotation domain. -/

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
namespace SiegelDisc
open Schroeder ANNS.ChapterIII.SmallCycles
open scoped ENNReal NNReal
variable {μ x y z : ℂ} {f g h k : ℂ → ℂ} {p q : Series} {U V : Set ℂ}
  {r s : ℝ} {R S : ℝ≥0∞} {n : ℕ}
  {b c : ℂ} {θ : ℝ}
open ANNS.ChapterIV.Suspension
open ANNS.ChapterIII
theorem Ambient.riemann (a : Ambient f μ U) (l : V ⊆ U) (o : IsOpen V)
    (i : IsSimplyConnected V) (p : V ≠ univ) (v : (0:ℂ) ∈ V) (t : MapsTo f V V) :
    ∃ h g : ℂ → ℂ, Biholomorphic h g (ball 0 1) V ∧ h 0 = 0 ∧
      (∀ x ∈ ball (0:ℂ) 1, f (h x) = h (μ*x)) ∧ Coordinate f μ U h 1 ∧ region h 1 = V := by
  obtain ⟨g,h,w,e⟩ := Uniformization.riemann_mapping_at o i p v
  exact ⟨h,g,w.symm,disk_center w e v,disk_conjugacy a l v t w e,disk_coordinate a l v t w e⟩

theorem Ambient.invariant_auto (a : Ambient f μ U) (l : V ⊆ U) (o : IsOpen V)
    (i : IsSimplyConnected V) (p : V ≠ univ) (v : (0:ℂ) ∈ V) (t : MapsTo f V V) :
    BijOn f V V ∧ AnalyticOnNhd ℂ f V ∧ AnalyticOnNhd ℂ (invFunOn f V) V := by
  obtain ⟨_,_,_,_,_,w,b⟩ := a.riemann l o i p v t
  have h := w.normalize.automorphism a
  rwa [w.same_image,b] at h
end SiegelDisc
end
end ANNS.ChapterIII.Dynamics
