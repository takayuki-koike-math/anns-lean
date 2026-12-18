module

public import Oka.NormalizeGraphRegular

/-! Identification with the reduced analytic structure at arbitrary branches. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Second FiniteMap
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {p x : X} {U D : Opens X} {f g : X → ℂ}
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable [NormedAddCommGroup W] [NormedSpace ℂ W]
variable {Z : Set V} {T : Set W} {u : X → V} {v : V → X}
variable {I : Type} [Fintype I]
variable {z w : Branch A}
variable {P Q : Opens (Branch A)}
variable {G : I → X → ℂ} {a : Functions X} {b : Branch A → ℂ}
variable (h : ∀ x : U, Param A Z u v x) (t : ∀ x : U, Frame A G x)
variable {d : V → ℂ} {F : I → V → ℂ} (y : pre (projection A) U)
variable (e : Equations A u G d F y.val.base)

variable [T2Space X]

include h t in
theorem pull_coordinates (a : Atlas A) (hw : w.base ∈ U) {H : V × (I → ℂ) → ℂ}
    (k : AnalyticAt ℂ H (coordinates u G w)) :
    Hol (functions A) w (H ∘ coordinates u G) := by
  have n := (coordinates_cont (w := w) (h ⟨_,hw⟩) (t ⟨_,hw⟩)).tendsto
  have i := ((continuous_base A).tendsto w).eventually (U.isOpen.eventually_mem hw)
  have j := n.eventually k.eventually_analyticAt
  apply hol_of_main a
  · filter_upwards [i,j] with z hz he hr
    exact pull_regular (h ⟨_,hz⟩) (t ⟨_,hz⟩) hr he
  · filter_upwards [i,j] with z hz he
    exact he.continuousAt.comp (coordinates_cont (w := z) (h ⟨_,hz⟩) (t ⟨_,hz⟩))

include h t in
theorem hol_coordinates (a : Atlas A) (hw : w.base ∈ U) :
    Hol (functions A) w b ↔ ∃ H : V × (I → ℂ) → ℂ, AnalyticAt ℂ H (coordinates u G w) ∧
      b =ᶠ[𝓝 w] H ∘ coordinates u G := by
  refine ⟨ambient_rep (h ⟨_,hw⟩) (t ⟨_,hw⟩),?_⟩
  rintro ⟨H,hH,r⟩
  exact (pull_coordinates h t a hw hH).congr r.symm
end Oka.Grauert.Normalize
