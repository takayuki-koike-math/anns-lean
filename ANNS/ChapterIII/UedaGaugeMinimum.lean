module

public import ANNS.ChapterIII.UedaSmallTransition

/-! # ANNS III.2.204. The infimum in (236) is attained, even without compact intersections -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.UedaEstimate

open Set Metric
set_option backward.defeqAttrib.useBackward true
open ComplexGeometry Filter
open scoped Topology
variable {X J I : Type} [TopologicalSpace X] {A : Atlas X} {U : J → Opens X}
variable {x y : X} {f : X → ℂ}

variable {t : J → J → X → ℂ}

def feasible (U : J → Opens X) (t : J → J → X → ℂ) (B : ℝ) : Set (J → Circle) :=
  {v | Residual U t (fun i _ => (v i).val) B}

theorem feasible_closed (U : J → Opens X) (t : J → J → X → ℂ) (B : ℝ) :
    IsClosed (feasible U t B) := by
  unfold feasible Residual
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun i => isClosed_iInter fun j =>
    isClosed_iInter fun x => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => ?_
  exact isClosed_le (by fun_prop) continuous_const

theorem minimum (h : Unitary U t) : GaugeBound U t (distance U t) := by
  let D := {B : ℝ // GaugeBound U t B}
  have : Nonempty D := ⟨⟨_,gauge_two h⟩⟩
  let F (b : D) := feasible U t b.val
  have mono {a b : D} (e : a.val ≤ b.val) : F a ⊆ F b :=
    fun _ p i j x hi hj => (p i j x hi hj).trans e
  have dir : Directed (· ⊇ ·) F := by
    intro a b
    rcases le_total a.val b.val with hab|hab
    · exact ⟨a,Subset.rfl,mono hab⟩
    exact ⟨b,mono hab,Subset.rfl⟩
  have hn (b : D) : (F b).Nonempty := by
    obtain ⟨_,u,hu,hv⟩ := b.property
    exact ⟨fun i => ⟨u i,mem_sphere_zero_iff_norm.mpr (hu i)⟩,hv⟩
  have hc (b : D) : IsClosed (F b) := feasible_closed _ _ _
  obtain ⟨w,hw⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    F dir hn (fun b => (hc b).isCompact) hc
  refine ⟨distance_nonneg h,fun i => (w i).val,fun i => Circle.norm_coe _,?_⟩
  intro i j x hi hj
  exact le_csInf ⟨_,gauge_two h⟩ fun B hB => (Set.mem_iInter.mp hw ⟨B,hB⟩) i j x hi hj

end ANNS.ChapterIII.UedaEstimate
