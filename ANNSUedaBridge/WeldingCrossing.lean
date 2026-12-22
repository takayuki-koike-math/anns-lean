module

public import ANNSUedaBridge.WeldingProjection

/-! # ANNS III.3.11. Crossing the smooth boundary along a short interval. -/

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

theorem JordanDisk.cross (p : JordanDisk f) (h : s ≤ t)
    (i : shift y a s ∈ domain f) (j : shift y a t ∉ domain f) :
    ∃ r ∈ Icc s t, shift y a r ∈ edge f := by
  by_contra! q
  let T := shift y a '' Icc s t
  have e : IsPreconnected T := isPreconnected_Icc.image _ (shift_cont y a).continuousOn
  have l : T ⊆ domain f ∪ (filled f)ᶜ := by
    rintro _ ⟨r,hr,rfl⟩
    by_cases b : shift y a r ∈ domain f
    · exact Or.inl b
    refine Or.inr fun m => q r hr ?_
    rw [← p.frontier,p.open_domain.frontier_eq,p.close]
    exact ⟨m,b⟩
  have d : Disjoint (domain f) (filled f)ᶜ :=
    disjoint_compl_right.mono_left (image_mono ball_inside)
  have c : T ⊆ domain f := e.subset_left_of_subset_union p.open_domain
    p.precompact.isClosed.isOpen_compl d l ⟨_,⟨s,left_mem_Icc.mpr h,rfl⟩,i⟩
  exact j (c ⟨t,right_mem_Icc.mpr h,rfl⟩)

theorem JordanDisk.cross_rev (p : JordanDisk f) (h : s ≤ t)
    (i : shift y a s ∈ filled f) (j : shift y a t ∉ domain f) :
    ∃ r ∈ Icc s t, shift y a r ∈ edge f := by
  by_cases u : shift y a s ∈ domain f
  · exact p.cross h u j
  refine ⟨s,left_mem_Icc.mpr h,?_⟩
  rw [← p.frontier,p.open_domain.frontier_eq,p.close]
  exact ⟨i,u⟩

theorem JordanDisk.cross_from_right (p : JordanDisk f) (h : s ≤ t)
    (i : shift y a s ∉ domain f) (j : shift y a t ∈ domain f) :
    ∃ r ∈ Icc s t, shift y a r ∈ edge f := by
  have e (q : ℝ) : shift y (-a) (-q) = shift y a q := by simp [shift]
  obtain ⟨u,hu,b⟩ := p.cross (y:=y) (a:=-a) (neg_le_neg h) (by rwa [e]) (by rwa [e])
  exact ⟨-u,⟨le_neg.mpr hu.2,neg_le.mp hu.1⟩,by rw [← e,neg_neg];exact b⟩

end Welding
end
end ANNS.ChapterIII.Dynamics
