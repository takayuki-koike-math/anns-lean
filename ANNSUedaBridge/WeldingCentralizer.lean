module

public import ANNSUedaBridge.WeldingDensity

/-! # ANNS III.3.11. Continuous circle semiconjugacies of the same irrational rotation. -/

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

namespace Welding
variable {f g h k u v : ℂ → ℂ} {x y z d e μ : ℂ} {r : ℝ} {U V : Set ℂ}

open ANNS.ChapterIII.SmallCycles

def Conjugates (μ : ℂ) (k f : ℂ → ℂ) :=
  ∀ z ∈ rim, f (k z) = k (μ*z)

theorem rim_one : (1:ℂ) ∈ rim := norm_one

theorem rim_pow (t : μ ∈ rim) (n : ℕ) : μ^n ∈ rim := by
  change ‖μ^n‖ = 1
  rw [norm_pow,show ‖μ‖ = 1 from t,one_pow]

theorem Conjugates.rot (p : Conjugates μ k f) (t : x ∈ rim) :
    Conjugates μ (k ∘ rotBy x) f := by
  intro z hz
  rw [comp_apply,p _ (rotation_maps t hz),comp_apply,rotBy,rotBy,mul_left_comm μ x]

theorem Conjugates.rigid (p : Conjugates μ k f) (q : Conjugates μ h f)
    (t : μ ∈ rim) (v : Aperiodic μ) (u : ContinuousOn k rim)
    (w : ContinuousOn h rim) (e : k 1 = h 1) : EqOn k h rim := by
  apply eq_of_orbit t v u w
  intro n
  induction n with
  | zero => simpa only [pow_zero]
  | succ n ih => rw [pow_succ',← p _ (rim_pow t n),← q _ (rim_pow t n),ih]

theorem Conjugates.classify (p : Conjugates μ k f) (q : Conjugates μ h f)
    (t : μ ∈ rim) (v : Aperiodic μ) (u : ContinuousOn k rim)
    (w : ContinuousOn h rim) (s : SurjOn k rim rim) (m : MapsTo h rim rim) :
    ∃ a ∈ rim, EqOn h (k ∘ rotBy a) rim := by
  obtain ⟨a,ha,e⟩ := s (m rim_one)
  refine ⟨a,ha,q.rigid (p.rot ha) t v w
    (u.comp (rotation_positive a).continuousOn (rotation_maps ha)) ?_⟩
  simp only [comp_apply,rotBy,mul_one,e]

theorem centralizer (p : Conjugates μ h (rotBy μ)) (t : μ ∈ rim)
    (v : Aperiodic μ) (w : ContinuousOn h rim) (m : MapsTo h rim rim) :
    ∃ a ∈ rim, EqOn h (rotBy a) rim := by
  have e : Conjugates μ id (rotBy μ) := fun _ _ => rfl
  exact e.classify p t v continuousOn_id w (fun z hz => ⟨z,hz,rfl⟩) m

end Welding
end
end ANNS.ChapterIII.Dynamics
