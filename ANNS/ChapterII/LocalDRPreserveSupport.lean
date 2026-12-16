module

public import ANNS.ChapterII.LocalDRSupport

/-! # ANNS II.3.65, II.3.73. For a termwise injection of sheaves of sections, support is preserved exactly. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham

open FunctionRegularity SheafModules
open scoped ContDiff Manifold
variable {X : TopCat.{0}} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E X] {U V W : Opens X} {P Q : LinearOpenPresheaf.{0,0} X}
variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X] [T2Space X] [SigmaCompactSpace X]

namespace Weights

variable (w : Weights E P)


variable (v : Weights E Q) (f : LinearOpenPresheaf.Hom P Q)
    (h : ∀ U, Function.Injective (f.component U))

include h in
theorem support_injective (x : P.obj ⊤) :
    v.support (f.component ⊤ x) = w.support x := by
  have aux (S : Set X) (hs : IsClosed S) :
      v.support (f.component ⊤ x) ⊆ S ↔ w.support x ⊆ S := by
    rw [v.supported_iff _ S hs,w.supported_iff _ S hs,← f.natural,
      map_eq_zero_iff _ (h _)]
  exact Set.Subset.antisymm ((aux _ (w.support_closed _)).mpr Set.Subset.rfl)
    ((aux _ (v.support_closed _)).mp Set.Subset.rfl)

include h in
theorem compact_injective (x : P.obj ⊤) :
    f.component ⊤ x ∈ v.compact ↔ x ∈ w.compact := by
  change IsCompact (v.support _) ↔ IsCompact (w.support _)
  rw [support_injective w v f h]

end Weights

end ANNS.ChapterII.LocalDeRham
