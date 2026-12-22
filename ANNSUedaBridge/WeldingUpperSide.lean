module

public import ANNSUedaBridge.WeldingNormalDirection
public import Mathlib.Analysis.Complex.Convex

/-! # ANNS III.3.11. Mapping a half disc to the exterior. -/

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
open ANNS.ChapterIII
variable {L : ℂ → ℂ} {N : WithTop ℕ∞}

open Complex (I)
variable {φ ψ : ℝ → ℂ} {n m₁ : ℕ}

def upperSide := {z : ℂ | 0 < z.im}
def lowerSide := {z : ℂ | z.im < 0}

theorem Straightens.above (p : Straightens f F L x d) (q : JordanDisk f) :
    ∀ᶠ z in 𝓝 0, 0 < z.im → F z ∉ filled f := by
  obtain ⟨r,hr,b⟩ := Metric.mem_nhds_iff.mp p.line_iff
  let U := ball (0:ℂ) r ∩ upperSide
  have s : Convex ℝ U := (convex_ball _ _).inter (convex_halfSpace_im_gt _)
  have j : Disjoint (F '' U) (edge f) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨z,hz,rfl⟩ h
    exact (show 0 < z.im from hz.2).ne ((b hz.1).mp h).symm
  have m : (F '' U ∩ (filled f)ᶜ).Nonempty := by
    have g := shift_at x (I*d)
    obtain ⟨t,⟨l,i⟩,h,c⟩ := ((p.ray.and p.positive).and ((g.eventually p.right).and
      ((p.tendsto.comp g).eventually (ball_mem_nhds _ hr)))).exists
    exact ⟨_,⟨_,⟨c,i⟩,h⟩,l⟩
  have v := q.stay_out (s.isPreconnected.image F p.jet.continuous.continuousOn) j m
  filter_upwards [ball_mem_nhds _ hr] with z hz i
  exact v ⟨z,⟨hz,i⟩,rfl⟩

theorem JordanDisk.stay_in (p : JordanDisk f) (h : IsPreconnected U)
    (b : Disjoint U (edge f)) (m : (U ∩ domain f).Nonempty) : U ⊆ domain f := by
  apply h.subset_left_of_subset_union p.open_domain p.precompact.isClosed.isOpen_compl
    (disjoint_compl_right.mono_left (image_mono ball_inside)) _ m
  intro z hz
  by_cases e : z ∈ domain f
  · exact Or.inl e
  refine Or.inr fun l => Set.disjoint_left.mp b hz ?_
  rw [← p.frontier,p.open_domain.frontier_eq,p.close]
  exact ⟨l,e⟩

end Welding
end
end ANNS.ChapterIII.Dynamics
