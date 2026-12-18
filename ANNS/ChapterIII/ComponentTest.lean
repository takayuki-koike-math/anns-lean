module

public import ANNS.ChapterIII.AnalyticFiniteUnion
public import ANNS.ChapterIII.NonreducedSingular

/-! # ANNS III.2.52. Combining rank conditions in mixed dimension -/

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
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace SingularLocus

open Reduction DefiningIdeal Components

open Dimension Branches

theorem regular_dimension (h : IsComplexSpace R) {i : pieces R}
    (hx : x ∈ family R i) (hr : NonSingularAt R x) :
    componentDim R i = localDim R x :=
  dim_at_regular h ((piece_properties h i).2.2.le ⟨hx,((regular_iff h).mp hr).1⟩)

theorem test (h : IsComplexSpace R) (x : R.space) (E : ℕ → Set R.space)
    (ha : ∀ d, Analytic R x (setGerm R x (E d)))
    (he : ∀ᶠ y in 𝓝 x, ∀ i, y ∈ family R i → ∀ d : ℕ, componentDim R i = d →
      (y ∈ singular R ↔ y ∈ E d)) :
    Analytic R x (setGerm R x (singular R)) := by
  choose d hd using component_finite h
  let Z := fun i ↦ family R i ∩ E (d i)
  have hZ := finite_union h x Z (maximum_components h x).1 fun i ↦
    germs_inter h (analytic_germ (family_properties h i).2.1 x) (ha (d i))
  have eq : setGerm R x (singular R) =
      setGerm R x (⋃ i ∈ {i | x ∈ family R i}, Z i) := by
    rw [setGerm_eq]
    filter_upwards [he,through_near h x] with y hy ht
    change y ∈ singular R ↔ y ∈ ⋃ i ∈ {i | x ∈ family R i}, Z i
    rw [Set.mem_iUnion₂]
    constructor
    · intro hr
      obtain ⟨i,hi,_⟩ := (maximum_components h y).2.1
      exact ⟨i,ht i hi,hi,(hy i hi _ (hd i)).mp hr⟩
    rintro ⟨i,_,hi,hs⟩
    exact (hy i hi _ (hd i)).mpr hs
  rwa [eq]

end SingularLocus

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
