module

public import ANNSUedaBridge.WeldingBoundaryTheorem

/-! # ANNS III.3.11. Translations preserve the exterior chart. -/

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

open MeasureTheory
open ANNS.ChapterII.CauchyOperator
open ANNS.ChapterIII.Uniformization.Planar
open scoped ENNReal
variable {D : Set ℂ} {u : ℂ → ℝ}

open scoped ComplexConjugate
variable {p q p₁ p₂ q₁ q₂ : ℝ}

variable {j : ℕ} {c : ℝ}

def moveBy (a : ℂ) (f : ℂ → ℂ) (z : ℂ) := f z + a

theorem Loop.move (p : Loop f) (a : ℂ) : Loop (moveBy a f) := by
  refine ⟨fun _ h _ j e => p.inj h j (add_right_cancel e),
    fun z hz => (p.curve z hz).add contDiffAt_const,?_⟩
  intro z hz
  have d := ((p.curve z hz).differentiableAt (by simp)).hasDerivAt.add_const a
  change deriv (fun t => (f ∘ plot z) t + a) 0 ≠ 0
  rw [d.deriv]
  exact p.regular z hz

theorem Exterior.move (p : Exterior f g) (a : ℂ) :
    Exterior (moveBy a f) (moveBy a g) := by
  refine ⟨p.open_hol.add_const _,p.closed_cont.add continuousOn_const,p.loop.move a,
    ⟨?_,?_,?_⟩,?_,?_⟩
  · intro z hz m
    obtain ⟨y,hy,e⟩ := m
    exact p.bij.mapsTo hz ⟨y,hy,add_right_cancel e⟩
  · exact fun _ hx _ hy i => p.bij.injOn hx hy (add_right_cancel i)
  · intro z hz
    have i : z - a ∉ f '' inside := by
      rintro ⟨w,hw,e⟩
      exact hz ⟨w,hw,(eq_sub_iff_add_eq.mp e)⟩
    obtain ⟨y,hy,e⟩ := p.bij.surjOn i
    exact ⟨y,hy,eq_sub_iff_add_eq.mp e⟩
  · change ((fun z => z+a) ∘ f) '' rim = ((fun z => z+a) ∘ g) '' rim
    rw [image_comp,image_comp,p.same]
  exact (Homeomorph.addRight a).isClosedEmbedding.tendsto_cocompact.comp p.infinity

end Welding
end
end ANNS.ChapterIII.Dynamics
