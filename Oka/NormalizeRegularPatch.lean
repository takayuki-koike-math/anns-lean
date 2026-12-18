module

public import Oka.NormalizeEuclideanModel
public import Oka.CoordinateMaximal

/-! Euclidean patches of the reduced structure at regular points. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 620000
open Transfer Stein AnalyticSheaf Cartan Second FiniteMap
open scoped ENat
variable {X : Type} [TopologicalSpace X] {A : Functions X}
variable {p : X} {U : Opens X}
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable [NormedAddCommGroup W] [NormedSpace ℂ W]
variable {Z : Set V} {u : X → V} {v : V → X} {a : V}
variable {π : V → W} {σ : W → V}

theorem patch_inside (h : p ∈ reg A) (u : p ∈ U) :
    ∃ D : Opens X, p ∈ D ∧ D ≤ U ∧
      ∃ r : ℕ, Nonempty (Coordinate.Patch (onOpen A D) (Fin r)) := by
  obtain ⟨r,w,j,c⟩ := model_of_reg h
  obtain ⟨S,k,o,t⟩ := mem_nhds_iff.mp c
  let D : Opens X := ⟨S,o⟩ ⊓ U
  have l : ∀ x : D, Param A univ w j x := fun x => k x.property.1
  let f : D → Fin r → ℂ := fun x => w x
  have e : IsOpen (range f) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨x,rfl⟩
    filter_upwards [param_range l x] with z hz using hz.mpr trivial
  have b : Topology.IsOpenEmbedding f := ⟨(presentation_of_param l).embedding,e⟩
  exact ⟨D,⟨t,u⟩,inf_le_right,r,⟨f,presentation_of_param l,b.isOpenMap⟩⟩
end Oka.Grauert.Normalize
