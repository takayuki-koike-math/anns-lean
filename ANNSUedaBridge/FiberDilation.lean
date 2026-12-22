module

public import ANNSUedaBridge.PartialWeight

/-! # ANNS IV.3.3. Scalar multiplication and holomorphic deformations fixing the center. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 360000
set_option synthInstance.maxHeartbeats 110000
set_option Elab.async false


open Metric Homogeneous
open scoped ContDiff Manifold
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    {C : Set X} {U V : Opens X} {x : X} {n : ℕ}

/-- A holomorphic deformation, fixed on C, from a retraction to the identity.
Only these properties of scalar multiplication in the fibers are used. -/
structure Dilation (C : Set X) where
  act : ℂ → X → X
  hol : ContMDiff (ModelWithCorners.prod 𝓘(ℂ) 𝓘(ℂ,ℂ × ℂ)) 𝓘(ℂ,ℂ × ℂ) ∞ (uncurry act)
  center : ∀ y,act 0 y ∈ C
  one : ∀ y,act 1 y = y
  fixed : ∀ t,∀ y ∈ C,act t y = y

namespace Dilation
variable (d : Dilation C)

theorem time (x : X) : Continuous (fun t => d.act t x) :=
  d.hol.continuous.comp (continuous_id.prodMk continuous_const)

theorem parameter (t : ℂ) : Continuous (d.act t) :=
  d.hol.continuous.comp (continuous_const.prodMk continuous_id)

theorem line {t : ℂ} {g : X → ℂ}
    (hg : ContMDiffAt 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ g (d.act t x)) :
    AnalyticAt ℂ (fun u => g (d.act u x)) t := by
  have h1 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (fun u => g (d.act u x)) t :=
    hg.comp t ((d.hol (t,x)).comp t (contMDiffAt_id.prodMk contMDiffAt_const))
  have h : ContDiffAt ℂ 1 (fun u => g (d.act u x)) t :=
    (contMDiffAt_iff_contDiffAt.mp h1).of_le (by simp)
  exact DifferentiableOn.analyticAt (s := {u | ContDiffAt ℂ 1 (fun v => g (d.act v x)) u})
    (fun u hu => (show ContDiffAt ℂ 1 _ u from hu).differentiableAt (by simp)
      |>.differentiableWithinAt) (h.eventually (by simp))

def weight (n : ℕ) (g : X → ℂ) (x : X) :=
  coeff n (fun t => g (d.act t x))

variable [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X]

theorem hol_weight {g : X → ℂ} (n : ℕ)
    (hg : ContMDiffAt 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ g (d.act 0 x)) :
    ContMDiffAt 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ (d.weight n g) x :=
  hol_coeff (F := g ∘ uncurry d.act) (hg.comp (0,x) (d.hol _)) n

end Dilation
end
end ANNS.ChapterIV.JetTopology
