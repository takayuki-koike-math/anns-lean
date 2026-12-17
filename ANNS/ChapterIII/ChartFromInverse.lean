module

public import ANNS.ChapterIII.NewCoordinates
public import ANNS.ChapterIII.OperatorCoefficients

/-! # ANNS III.2.15. Holomorphic local coordinates with a holomorphic inverse. -/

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

theorem admits_of_inverse (e : OpenPartialHomeomorph X (H n))
    (h : ∀ z ∈ e.source, A.Good e z)
    (g : ∀ w ∈ e.target, (plain n).RegularAt A e.symm w) :
    A.Admits ⟨n,e⟩ := by
  intro z hz
  refine ⟨⟨continuousAt_id,h z hz⟩,continuousAt_id,?_⟩
  have ht := (g (e z) (e.map_source hz)).2
  rw [e.left_inv hz] at ht
  exact ht

theorem good_add_const {D : Type} [NormedAddCommGroup D] [NormedSpace ℂ D] {u : X → D}
    (h : A.Good u x) (v : D) : A.Good (fun z ↦ u z + v) x :=
  h.add (good_const v)

theorem good_sub_const {D : Type} [NormedAddCommGroup D] [NormedSpace ℂ D] {u : X → D}
    (h : A.Good u x) (v : D) : A.Good (fun z ↦ u z - v) x := by
  simpa only [sub_eq_add_neg] using good_add_const h (-v)

def translate (v : H n) := (Homeomorph.subRight v).toOpenPartialHomeomorph

theorem admits_shift {e : OpenPartialHomeomorph X (H n)} (he : A.Admits ⟨n,e⟩)
    (v : H n) : A.Admits ⟨n,e.trans (translate v)⟩ :=
  he.post (fun _ _ ↦ analyticAt_id.sub analyticAt_const)
    (fun _ _ ↦ analyticAt_id.add analyticAt_const)


end Atlas

end ANNS.ChapterIII.ComplexGeometry
