module

public import ANNS.ChapterIII.ChartFromInverse

/-! # ANNS III.2.15. Transport of an admissible chart by a local isomorphism. -/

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

theorem inverse_regular {f : OpenPartialHomeomorph X (H n)} (h : A.Admits ⟨n,f⟩)
    {z : H n} (hz : z ∈ f.target) : (plain n).RegularAt A f.symm z := by
  refine ⟨f.symm.continuousAt hz,?_⟩
  have he : AnalyticAt ℂ ((A.chart (f.symm z)).e ∘ f.symm) (f (f.symm z)) :=
    (h _ (f.map_target hz)).2.2
  rwa [f.right_inv hz] at he

theorem pull_chart (e : OpenPartialHomeomorph X Y)
    (h : ∀ x ∈ e.source, A.RegularAt B e x) (k : ∀ y ∈ e.target, B.RegularAt A e.symm y)
    {a : OpenPartialHomeomorph Y (H n)} (ha : B.Admits ⟨n,a⟩) :
    A.Admits ⟨n,e.trans a⟩ := by
  apply admits_of_inverse
  · exact fun z hz ↦ (good_chart ha hz.2).comp (h _ hz.1)
  · exact fun w hw ↦ (k _ hw.2).comp (inverse_regular ha hw.1)

end Atlas

end ANNS.ChapterIII.ComplexGeometry
