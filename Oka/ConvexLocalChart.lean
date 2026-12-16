module

public import Oka.ConvexLocalComparison

/-! An open embedding of a neighborhood in the global quotient into a local Stein model. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Convexity
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {A : Functions X} {B : Functions Y} {C : Functions Z}
variable {U V W : Opens X} {K L : Set X} {x : X} {I : Type} [Fintype I]

namespace Model
open Stein.Open
variable [LocallyCompactSpace X] (H : Convex A) (M : Model A U)
variable [T2Space X] [SecondCountableTopology X] (a : Atlas A)

def atSection (z : inner H U) : U :=
  ⟨select z.val,(mem_inner H).mp z.property _ (point_select _)⟩

def comparison (z : inner H U) : M.Y := M.j (atSection H z)

omit [T2Space X] [SecondCountableTopology X] in
theorem comp_injective : Function.Injective (M.comparison H) := by
  intro z t e
  have h : point A (select z.val) = point A (select t.val) :=
    M.to_point (x := atSection H z) (y := atSection H t) e
  rw [point_select,point_select] at h
  exact Subtype.ext h

include a

theorem comp_eq (z : inner H U) (y : U) :
    M.comparison H z = M.j y ↔ z.val = point A y.val := by
  have h : point A (atSection H z).val = z.val := point_select z.val
  calc
    _ ↔ point A (atSection H z).val = point A y.val :=
      M.eq_iff H a _ _ (by rw [h]; exact z.property)
    _ ↔ _ := by rw [h]

theorem comp_cont : Continuous (M.comparison H) := by
  let D := inner H U
  let l : pre (π A) D → U := Set.inclusion (inner_le H)
  apply ((quotient A).restrictPreimage_isOpen D.isOpen).continuous_iff.mpr
  have e : M.comparison H ∘ (D : Set (Space A)).restrictPreimage (point A) = M.j ∘ l :=
    funext fun z => (M.comp_eq H a _ _).mpr rfl
  rw [e]
  exact M.j.hom.continuous.comp (chart_of_le A (inner_le H)).emb.continuous

theorem image_eq (V : Opens (inner H U)) :
    M.j ⁻¹' (M.comparison H '' (V : Set (inner H U))) =
      (fun y : U => point A y.val) ⁻¹' up (inner H U) V := by
  ext y
  exact ⟨by rintro ⟨z,hz,e⟩; exact ⟨z,hz,(M.comp_eq H a z y).mp e⟩,
    by rintro ⟨z,hz,e⟩; exact ⟨z,hz,(M.comp_eq H a z y).mpr e⟩⟩

theorem embedding : Topology.IsOpenEmbedding (M.comparison H) := by
  refine Topology.isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
    ⟨M.comp_cont H a,M.comp_injective H,?_⟩
  intro V hV
  apply (M.proper.isClosedMap.isQuotientMap M.j.hom.continuous M.full.onto).isCoinducing.isOpen_preimage.mp
  rw [show M.j ⁻¹' (M.comparison H '' V) = _ from M.image_eq H a ⟨V,hV⟩]
  exact (up (inner H U) ⟨V,hV⟩).isOpen.preimage ((quotient A).continuous.comp continuous_subtypeVal)

end Model
end Oka.Grauert.Convexity
