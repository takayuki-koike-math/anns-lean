module

public import ANNSUedaBridge.WeldingEdgeImage

/-! # ANNS III.3.11. Separating boundary regularity from exterior uniformization. -/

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

/-- Smooth boundary extension only for an already constructed exterior
bijection. No existence of a Riemann map or equality of images is assumed. -/
def BoundaryValues : Prop :=
  ∀ f g h : ℂ → ℂ, JordanDisk f → f 0 = 0 →
    Biholomorphic g h ocean (filled f)ᶜ → Tendsto g (cocompact ℂ) (cocompact ℂ) →
    ∃ G : ℂ → ℂ, EqOn G g ocean ∧ ContinuousOn G outside ∧ Loop G

theorem JordanDisk.extend (p : JordanDisk f) (q : Biholomorphic g h ocean (filled f)ᶜ)
    (m : Tendsto g (cocompact ℂ) (cocompact ℂ))
    (e : EqOn G g ocean) (c : ContinuousOn G outside) (v : Loop G) :
    Exterior f G := by
  refine ⟨q.forward.differentiableOn.congr e,c,v,?_,boundary_eq p q m c e,out_infinite m e⟩
  exact q.bijOn.congr e.symm

theorem JordanDisk.exterior (p : JordanDisk f) (j : f 0 = 0) (b : BoundaryValues) :
    ∃ G, Exterior f G := by
  obtain ⟨g,h,q,m⟩ := p.exterior_chart j
  obtain ⟨G,e,c,w⟩ := b f g h p j q m
  exact ⟨G,p.extend q m e c w⟩

theorem boundary_example (a : Perturbation) (b : BoundaryValues) :
    ∃ θ : ℝ, Irrational θ ∧ ∃ u v k l, SmoothOnly (rot θ) u v k l := by
  obtain ⟨θ,f,p⟩ := smooth_disc a
  have q : JordanDisk f := ⟨p.disc,p.inj,p.loop⟩
  obtain ⟨G,w⟩ := q.exterior p.zero b
  exact ⟨_,p.irrational,_,_,_,_,p.weld w⟩

end Welding
end
end ANNS.ChapterIII.Dynamics
