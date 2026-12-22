module

public import ANNSUedaBridge.WeldingUpperSide

/-! # ANNS III.3.11. The lower half disc lies on the bounded side. -/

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

theorem Straightens.on_edge (p : Straightens f F L x d) : x ∈ edge f := by
  simpa only [Complex.ofReal_zero,p.zero] using p.real 0

theorem Straightens.below (p : Straightens f F L x d) (q : JordanDisk f) :
    ∀ᶠ z in 𝓝 0, z.im < 0 → F z ∈ domain f := by
  obtain ⟨r,hr,b⟩ := Metric.mem_nhds_iff.mp p.line_iff
  let U := ball (0:ℂ) r ∩ lowerSide
  have s : Convex ℝ U := (convex_ball _ _).inter (convex_halfSpace_im_lt _)
  have j : Disjoint (F '' U) (edge f) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨z,hz,rfl⟩ h
    exact (show z.im < 0 from hz.2).ne ((b hz.1).mp h)
  have m : (F '' U ∩ domain f).Nonempty := by
    have v : x ∈ closure (domain f) := by rw [q.close];exact image_mono rim_in p.on_edge
    have := mem_closure_iff_nhdsWithin_neBot.mp v
    obtain ⟨y,hy,l,i,h⟩ := (show ∀ᶠ y in 𝓝[domain f] x,
        y ∈ domain f ∧ F (L y) = y ∧ L y ∈ ball (0:ℂ) r ∧
          (0 < (L y).im → F (L y) ∉ filled f) by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds p.right,
        mem_nhdsWithin_of_mem_nhds (p.tendsto (ball_mem_nhds _ hr)),
        (p.tendsto.mono_left nhdsWithin_le_nhds).eventually (p.above q)] with y a c e w
      exact ⟨a,c,e,w⟩).exists
    refine ⟨y,⟨L y,⟨i,?_⟩,l⟩,hy⟩
    have e : F (L y) ∈ domain f := by rwa [l]
    rcases lt_trichotomy (L y).im 0 with a|a|a
    · exact a
    · exact (q.exclude ((b i).mpr a) e).elim
    exact (h a (image_mono ball_inside e)).elim
  have h := q.stay_in (s.isPreconnected.image F p.jet.continuous.continuousOn) j m
  filter_upwards [ball_mem_nhds _ hr] with z hz i
  exact h ⟨z,⟨hz,i⟩,rfl⟩

end Welding
end
end ANNS.ChapterIII.Dynamics
