module

public import ANNS.ChapterIII.ProductAtlas

/-! # ANNS III.2.3(iv). Descent along a cover by local product coordinates -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace Atlas

variable {A : Atlas X} {B : Atlas Y} {C : Atlas Z} {F : X → Y} {G : Y → Z}
    {x : X} {f g : X → ℂ}

namespace Descent

variable (B : Atlas Y) (e : X → OpenPartialHomeomorph X Y)
    (cover : ∀ p, p ∈ (e p).source)

/-- Holomorphicity on the common image of the two local pieces, in the indicated order. -/
def Compatible (u v : OpenPartialHomeomorph X Y) : Prop :=
  ∀ x ∈ u.source ∩ v.source, B.RegularAt B (v ∘ u.symm) (u x)

def chart (p : X) : Chart X :=
  ⟨(B.chart (e p p)).dim,(e p).trans (B.chart (e p p)).e⟩

theorem change {p q x : X} (h : Compatible B (e p) (e q)) (hp : x ∈ (chart B e p).e.source)
    (hq : x ∈ (chart B e q).e.source) :
    Chart.RegularAt (chart B e p) (chart B e q) id x := by
  have h' : (e q ∘ (e p).symm) (e p x) ∈ (B.chart (e q q)).e.source := by
    rw [Function.comp_apply,(e p).left_inv hp.1]
    exact hq.2
  have hr := (coordinates (F := e q ∘ (e p).symm) (B.admits_chart (e p p))
    (B.admits_chart (e q q)) (x := e p x) hp.2 h').mp (h x ⟨hp.1,hq.1⟩)
  exact ⟨continuousAt_id,hr.2⟩

variable (h : ∀ p q, Compatible B (e p) (e q))

def atlas : Atlas X where
  chart := chart B e
  mem p := ⟨cover p,B.mem _⟩
  transition p q _ hp hq := change B e (h p q) hp hq

theorem forward {u : OpenPartialHomeomorph X Y} (hu : ∀ p, Compatible B (e p) u)
    (hx : x ∈ u.source) : (atlas B e cover h).RegularAt B u x := by
  have hy : B.RegularAt B (u ∘ (e x).symm) (e x x) := hu x x ⟨cover x,hx⟩
  unfold RegularAt at hy
  rw [Function.comp_apply,(e x).left_inv (cover x)] at hy
  exact ⟨u.continuousAt hx,hy.2⟩

theorem backward {u : OpenPartialHomeomorph X Y} (hu : ∀ p, Compatible B u (e p))
    (hx : x ∈ u.source) : B.RegularAt (atlas B e cover h) u.symm (u x) := by
  have hy := hu x x ⟨hx,cover x⟩
  unfold RegularAt at hy ⊢
  rw [Function.comp_apply,u.left_inv hx] at hy
  rw [u.left_inv hx]
  exact ⟨u.symm.continuousAt (u.map_source hx),hy.2⟩

end Descent

end Atlas

end ANNS.ChapterIII.ComplexGeometry
