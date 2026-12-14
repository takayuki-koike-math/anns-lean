module

public import ANNS.ChapterI.SurfacePolygon

/-! # I.7.7 · topology of the polygon model and an explicit quotient presentation
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open Set Function Topology unitInterval
open scoped Classical

namespace ANNS.AlgebraicTopology.Cell


open Filter
namespace Cylinder
open Space
variable {A X D Y : Type*} [TopologicalSpace A] [TopologicalSpace X]
  [TopologicalSpace D] [TopologicalSpace Y] {f : C(A,X)} {g : C(A,D)}

theorem local_eq [T2Space Y] {x y : X} {w : X → Y} {S : Set X}
    (h : NeBot (𝓝 x ⊓ 𝓝 y)) (ho : IsOpen S) (hw : ContinuousOn w S)
    (hx : x ∈ S) (hy : y ∈ S) : w x = w y :=
  tendsto_nhds_unique ((hw.continuousAt (ho.mem_nhds hx)).tendsto.mono_left inf_le_left)
    ((hw.continuousAt (ho.mem_nhds hy)).tendsto.mono_left inf_le_right)

theorem hausdorff [T2Space A] [T2Space X] [T2Space D] [Nonempty A]
    (f : C(A,X)) (g : C(A,D)) : T2Space (Space f g) := by
  apply t2_iff_nhds.mpr
  intro x y h
  have he := local_eq h isOpen_univ continuous_level.continuousOn trivial trivial
  cases x <;> cases y <;> simp only [level] at he
  · exact congrArg base (local_eq h openL foot_cont zero_ne_one zero_ne_one)
  · exact (zero_ne_one he).elim
  · rename_i a t h0 h1
    exact (h0 he.symm).elim
  · exact (one_ne_zero he).elim
  · exact congrArg tip (local_eq h openR vertex_cont one_ne_zero one_ne_zero)
  · rename_i a t h0 h1
    exact (h1 he.symm).elim
  · rename_i a t h0 h1 b
    exact (h0 he).elim
  · rename_i a t h0 h1 b
    exact (h1 he).elim
  · rename_i a t h0 h1 b u k0 k1
    have e : a = b := local_eq h (openL.inter openR) label_cont ⟨h1,h0⟩ ⟨k1,k0⟩
    subst b; subst u; rfl

end Cylinder

namespace Surface

open Cylinder Cylinder.Space Rose

theorem graph_t2 (g : ℕ) : T2Space (Graph (Handle g)) := by
  cases isEmpty_or_nonempty (Handle g) with
  | inr h => exact hausdorff _ _
  | inl h =>
    have H (z : Graph (Handle g)) : z = root (Handle g) := by
      cases z with
      | base a => cases a; rfl
      | tip a => exact isEmptyElim a
      | band a => exact isEmptyElim a.1
    exact t2_iff_nhds.mpr fun {x y} _ ↦ (H x).trans (H y).symm

theorem model_t2 (g : ℕ) : T2Space (Model g) := by
  let := graph_t2 g
  exact hausdorff _ _

theorem compact_model (g : ℕ) : CompactSpace (Model g) :=
  (quotient_polygon g).surjective.compactSpace (polygon g).continuous

/-- The setoid can be tested directly on the two boundary parameters. -/
def polygonSetoid (g : ℕ) : Setoid Disk := Setoid.ker (polygon g)

theorem polygon_rel (g : ℕ) (z w : Disk) : (polygonSetoid g).r z w ↔ Identified g z w :=
  polygon_eq_iff g z w

def polygon_group (g : ℕ) (x : Quotient (polygonSetoid g)) :
    Pi1 (Quotient (polygonSetoid g)) x ≃* GroupOf g :=
  surfaceGroup g (quotient_polygon g).homeomorph x

end Surface

end ANNS.AlgebraicTopology.Cell
