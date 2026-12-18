module

public import ANNS.ChapterIII.StrictSupport

/-! # ANNS III.2.70. A single prime and the distinction between its strict transform and its inverse image. -/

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

namespace Modification

open LocRingSpC

attribute [local instance] OpenLift.incl_open

variable {S L : LocRingSpC} {φ : T ⟶ R} {ψ : S ⟶ T}

open Components Dimension

open Cartier Cartier.Pullback

variable (h : IsComplexManifold R) (g : IsComplexManifold T)
    (f : Over φ A) (s : Small R A)

open Principal

theorem strict_single (P : Weil.Component R) :
    strictDivisor h g f (single P) = single (liftPrime h g f s P) := by
  apply Weil.ext
  intro Q
  rw [single_apply]
  by_cases hq : Q ∈ range (liftPrime h g f s)
  · obtain ⟨Z,rfl⟩ := hq
    rw [strict_at,single_apply]
    simp only [(lift_injective h g f s).eq_iff]
  rw [strict_else h g f s _ hq,ite_eq_right (fun he ↦ hq ⟨P,he.symm⟩)]

include h g f s in
theorem strict_ne_total (P : Weil.Component R) (ha : A ⊆ P.val)
    (Q : Weil.Component T) (he : Exceptional φ A Q) :
    strict φ A P.val ⊂ φ.val.base ⁻¹' P.val := by
  refine ⟨strict_subset φ _ (analytic_closed P.property.1),fun es ↦ ?_⟩
  have hc : Q = liftPrime h g f s P :=
    prime_eq g (he.trans ((preimage_mono ha).trans es))
  exact lift_nonexceptional h g f s P (hc ▸ he)

end Modification

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
