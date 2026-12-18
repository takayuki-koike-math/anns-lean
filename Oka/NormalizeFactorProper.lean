module

public import Oka.NormalizeProperFibre

/-! Proper surjections factor through proper maps under the usual separation conditions. -/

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
variable {p x y : X} {U D : Opens X} {f g : X → ℂ}
variable {r s : Y → ℂ}
variable {j : TopCat.of Y ⟶ TopCat.of X} {q : Y}
variable {u : Grauert.Map B A j}
variable {T : Type} [TopologicalSpace T] {C : Functions T}
variable {l : TopCat.of Y ⟶ TopCat.of T} {k : TopCat.of T ⟶ TopCat.of X}
variable {v : Grauert.Map B C l} {w : Grauert.Map C A k} {z : T}

theorem proper_left [T2Space T] [LocallyCompactSpace T]
    (e : l ≫ k = j) (h : IsProperMap j) : IsProperMap l := by
  apply isProperMap_iff_isCompact_preimage.mpr
  refine ⟨l.hom.continuous,?_⟩
  intro K hK
  apply (h.isCompact_preimage (hK.image k.hom.continuous)).of_isClosed_subset
    (hK.isClosed.preimage l.hom.continuous)
  exact fun y hy => ⟨l y,hy,congrArg (fun t => t y) e⟩

theorem proper_right [T2Space X] [LocallyCompactSpace X]
    (e : l ≫ k = j) (h : IsProperMap j) (s : Function.Surjective l) :
    IsProperMap k := by
  apply isProperMap_iff_isCompact_preimage.mpr
  refine ⟨k.hom.continuous,?_⟩
  intro K hK
  have i : k ⁻¹' K = l '' (j ⁻¹' K) := by
    rw [← e]
    exact (Set.image_preimage_eq _ s).symm
  rw [i]
  exact (h.isCompact_preimage hK).image l.hom.continuous
end Oka.Grauert.Normalize
