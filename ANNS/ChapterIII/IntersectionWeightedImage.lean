module

public import ANNS.ChapterIII.IntersectionConormal
public import ANNS.ChapterIII.IntersectionBranch

/-! # ANNS III.2.143. From the pulled ideal to a finite weighted sum over the image -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.ChapterII.SheafModules
open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open Descent
variable {R : LocRingSpC}

open Integration CurveIndex
variable {T S : LocRingSpC} {Z : Set R.space}

open IsLocalRing AnalyticGeometry.Codimension Principal
variable {x : R.space}

namespace Branch
variable (B : Branch R)

attribute [local instance] CurveIndex.carrierCompact
variable (h : IsComplexManifold R) {D : Weil.Divisor R} (hd : Weil.Effective D)
    (hp : HasPowers h hd B.map (weight D ∘ B.toFun))

include hp in
theorem weighted_preimage :
    ∃ I : Finset B.Y, (∀ y, y ∈ I ↔ B.toFun y ∈ Weil.support D) ∧
      B.degree (lineOf h D) = ∑ y ∈ I, (weight D (B.toFun y) : ℤ) := by
  let k := B.atlas.manifold
  let a := B.atlas.pure_iff.mpr B.pure
  obtain ⟨E,_,he,hs,ho⟩ := orders h k a hd B.map _ hp
  refine ⟨pointSupport k a E,fun y => (mem_pointSupport k a E y).trans ?_,?_⟩
  · rw [hs]
    rfl
  rw [degree_eq,he,divisor_value]
  exact (mass_sum k a E).trans (Finset.sum_congr rfl fun y _ => ho y)

include hp in
theorem weighted_range (hi : InjOn B.toFun (B.toFun ⁻¹' Weil.support D)) :
    ∃ I : Finset R.space, (∀ x, x ∈ I ↔ x ∈ range B.toFun ∩ Weil.support D) ∧
      B.degree (lineOf h D) = ∑ x ∈ I, (weight D x : ℤ) := by
  obtain ⟨I,hI,e⟩ := B.weighted_preimage h hd hp
  refine ⟨I.image B.toFun,?_,?_⟩
  · intro x
    rw [Finset.mem_image]
    exact ⟨fun ⟨y,hy,ey⟩ => ⟨⟨y,ey⟩,ey ▸ (hI y).mp hy⟩,by
      rintro ⟨⟨y,rfl⟩,hy⟩
      exact ⟨y,(hI y).mpr hy,rfl⟩⟩
  rw [Finset.sum_image (hi.mono (show (I:Set B.Y) ⊆ B.toFun ⁻¹' Weil.support D from
    fun y hy => (hI y).mp hy)),e]

end Branch

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection