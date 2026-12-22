module

public import ANNSUeda.LineAtlas

/-! # ANNS IV.8.13. The invertible sheaf of the divisor tensored with the inverse unitary extension. -/

@[expose] public section
open Set Filter Function CategoryTheory
open scoped Topology Manifold ContDiff
open Ueda Ueda.Geometry
namespace ANNS.ChapterIV.SmoothCurve
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}

variable {J K L : Type} {Ω Ψ : Set X}
  {A : System C J Ω} {B : System C K Ψ}

namespace System

variable (A : System C J Ω) (h : interior C = ∅)

/-- Atlas of O(C), in the frames 1/wᵢ. -/
def divisorLine (h : interior C = ∅) : Line A.domain where
  isOpen := A.isOpen
  g i j := (Cartier.global_ratio A.toCover A.toCover i j h).choose
  hol i j := (Cartier.global_ratio A.toCover A.toCover i j h).choose_spec.1
  ne i j := (Cartier.global_ratio A.toCover A.toCover i j h).choose_spec.2.1
  law i j k x hx := by
    let f := fun i j => (Cartier.global_ratio A.toCover A.toCover i j h).choose
    have e : ∀ i j y,y ∈ A.domain i ∩ A.domain j → A.coord i y = f i j y * A.coord j y :=
      fun i j => (Cartier.global_ratio A.toCover A.toCover i j h).choose_spec.2.2
    have c : ∀ i j,ContinuousOn (f i j) (A.domain i ∩ A.domain j) :=
      fun i j => (Cartier.global_ratio A.toCover A.toCover i j h).choose_spec.1.continuousOn
    have ho := ((A.isOpen i).inter (A.isOpen j)).inter (A.isOpen k)
    apply Cartier.cancel A.toCover k h ho inter_subset_right
      (((c i j).mono inter_subset_left).mul ((c j k).mono (fun _ hy => ⟨hy.1.2,hy.2⟩)))
      ((c i k).mono (fun _ hy => ⟨hy.1.1,hy.2⟩)) _ hx
    intro y hy
    change f i j y * f j k y * A.coord k y = f i k y * A.coord k y
    rw [mul_assoc,← e j k y ⟨hy.1.2,hy.2⟩,← e i j y hy.1,← e i k y ⟨hy.1.1,hy.2⟩]

theorem divisorLine_eq (h : interior C = ∅) (i j : J) (x : X)
    (hx : x ∈ A.domain i ∩ A.domain j) :
    A.coord i x = (A.divisorLine h).g i j x * A.coord j x :=
  (Cartier.global_ratio A.toCover A.toCover i j h).choose_spec.2.2 x hx

theorem transition_ne (i j : J) (x : X) (hx : x ∈ A.domain i ∩ A.domain j) :
    A.transition i j x ≠ 0 := fun e => by simpa [e] using A.unit_norm i j x hx

variable [T2Space X]

def normalExtension : Line A.domain where
  isOpen := A.isOpen
  g := A.transition
  hol i j x hx := by
    have hg : ContMDiffAt 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ (fun _ : X => A.transition i j x) x :=
      contMDiffAt_const
    exact (hg.congr_of_eventuallyEq (A.eventually_transition i j x hx)).contMDiffWithinAt
  ne := A.transition_ne
  law := A.cocycle

/-- The analytic Ueda line in the fixed unitary frames. -/
def ueda (h : interior C = ∅) : Line A.domain :=
  (A.divisorLine h).tensorDual A.normalExtension

theorem ueda_eq (h : interior C = ∅) (i j : J) (x : X)
    (hx : x ∈ A.domain i ∩ A.domain j) :
    A.coord i x = (A.ueda h).g i j x * (A.transition i j x * A.coord j x) := by
  change _ = (A.divisorLine h).g i j x / A.transition i j x * _
  rw [← mul_assoc,div_mul_cancel₀ _ (A.transition_ne i j x hx)]
  exact A.divisorLine_eq h i j x hx

end System

end
end ANNS.ChapterIV.SmoothCurve
