module

public import ANNSUedaBridge.WeldingMotion

/-! # ANNS III.3.11. A cutoff function for the local displacement. -/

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

open scoped ContDiff
variable {l m n : ℂ → ℂ}

open scoped ComplexConjugate
variable {a b : ℂ}

variable {R δ ε B t : ℝ} {pole : ℝ → ℂ}

variable {P F G : ℂ → ℂ}

variable {s u₀ v₀ : ℝ}

def cutoff (x : ℂ) (δ r : ℝ) (y : ℂ) := max 0 (min r (δ - dist y x))

theorem cutoff_escape (hr : 0 < r) (hy : y ∈ ball x δ) :
    cutoff x δ r y ∈ Ioc 0 r :=
  ⟨lt_max_of_lt_right (lt_min hr (sub_pos.mpr hy)),max_le hr.le (min_le_left _ _)⟩

theorem cutoff_off (hy : y ∉ ball x δ) : cutoff x δ r y = 0 :=
  max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr (not_lt.mp hy)))

theorem JordanDisk.patch (p : JordanDisk f) (hx : x ∈ edge f) :
    ∃ V ∈ 𝓝[edge f] x, ∃ H, Pushes f V H := by
  obtain ⟨a,r,hr,h⟩ := p.local_push hx
  obtain ⟨δ,hδ,m⟩ := Metric.eventually_nhds_iff.mp h
  let H (z : unitInterval × ℂ) := shift z.2 a ((z.1:ℝ)*cutoff x δ r z.2)
  have w (y : ℂ) (hy : y ∉ ball x δ) (t : unitInterval) : H (t,y) = y := by
    simp [H,cutoff_off hy]
  refine ⟨ball x δ,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hδ),H,?_,?_,?_,?_,?_⟩
  · unfold H shift cutoff
    fun_prop
  · intro y; simp [H]
  · filter_upwards [(isCompact_closedBall x δ).compl_mem_cocompact] with y hy
    exact w y (fun i => hy (ball_subset_closedBall i))
  · intro y hy t
    by_cases b : y ∈ ball x δ
    · rcases t.property.1.eq_or_lt with e|e
      · left; simp [H,← e]
      have v := cutoff_escape hr b
      exact Or.inr (m b hy _ ⟨mul_pos e v.1,
        (mul_le_of_le_one_left v.1.le t.property.2).trans v.2⟩)
    exact Or.inl (w y b t)
  intro y hy u
  simpa only [H,show ((1:unitInterval):ℝ) = 1 from rfl,one_mul] using m hy u _ (cutoff_escape hr hy)

theorem JordanDisk.pushes (p : JordanDisk f) : ∃ H, Pushes f (edge f) H := by
  refine p.loop.compact.induction_on (p := fun U => ∃ H, Pushes f U H)
    ⟨_,Pushes.id _⟩ ?_ ?_ (fun _ => p.patch)
  · rintro _ _ i ⟨H,h⟩
    exact ⟨H,h.mono i⟩
  rintro _ _ ⟨H,h⟩ ⟨L,l⟩
  exact ⟨_,h.union l⟩

end Welding
end
end ANNS.ChapterIII.Dynamics
