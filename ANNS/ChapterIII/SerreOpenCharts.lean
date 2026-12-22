module

public import ANNS.ChapterIII.SerreRankPieces

/-! # ANNS III.2.121. Restriction of pure-dimensional charts and their holomorphic Jacobians -/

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

namespace Serre

open Atlas HolBundle HolBundle.Presentation Dolbeault AnalyticGeometry
open ANNS.NonnegativeCohomology
open ANNS.ChapterII.Ringed.Descent.Frame
open scoped CousinData.Vector Bundle
variable {A : Atlas X} {x : X} {r s p q l : ℕ}
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
set_option maxHeartbeats 2150000

namespace OnOpen
variable (b : A.Pure n) (U : Opens X)

abbrev localInverse (p : U) :=
  U.isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph.localInverseAt p

theorem coordinates (p : U) : (Atlas.open_pure b U).coord p =
    (localInverse U p).symm.trans (b.coord p.val) := by
  suffices H : ∀ (m : ℕ) (c : OpenPartialHomeomorph X (H m)) (h : m = n),
      (h ▸ (localInverse U p).symm.trans c : OpenPartialHomeomorph U (H n)) =
      (localInverse U p).symm.trans (h ▸ c : OpenPartialHomeomorph X (H n)) from
    H _ _ (b p.val)
  rintro _ c rfl
  rfl

theorem value (p z : U) :
    (Atlas.open_pure b U).coord p z = b.coord p.val z.val := by
  rw [coordinates b U]
  exact congrArg (b.coord p.val)
    (congrFun (U.isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph.localInverseAt_symm p) z)

theorem image {p z : U} (hz : z ∈ ((Atlas.open_pure b U).coord p).source) :
    z.val ∈ (b.coord p.val).source := by
  rw [coordinates b U] at hz
  exact congrFun (U.isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph.localInverseAt_symm p) z ▸ hz.2

theorem near {p z : U} (hz : z ∈ ((Atlas.open_pure b U).coord p).source) :
    Subtype.val ∘ ((Atlas.open_pure b U).coord p).symm =ᶠ[𝓝 (b.coord p.val z.val)]
      (b.coord p.val).symm := by
  have hu := U.isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph
  have hi := image b U hz
  rw [coordinates b U] at hz ⊢
  have hx : z.val ∈ (localInverse U p).source := by
    rw [← congrFun (hu.localInverseAt_symm p) z]
    exact (localInverse U p).map_target hz.1
  filter_upwards [((b.coord p.val).tendsto_symm hi).eventually
    ((localInverse U p).open_source.eventually_mem hx)] with w hw
  exact hu.apply_localInverseAt_of_mem hw

theorem jacobian (p q z : U) (hp : z ∈ ((Atlas.open_pure b U).coord p).source) :
    Jacobian.hol (((Atlas.open_pure b U).coord p).symm.trans ((Atlas.open_pure b U).coord q))
      ((Atlas.open_pure b U).coord p z) =
    Jacobian.hol ((b.coord p.val).symm.trans (b.coord q.val)) (b.coord p.val z.val) := by
  rw [value b U,Jacobian.hol,Jacobian.hol]
  congr 2
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [near b U hp] with w hw
  exact (value b U q _).trans (congrArg (b.coord q.val) hw)

end OnOpen

end Serre

end ANNS.ChapterIII.ComplexGeometry
