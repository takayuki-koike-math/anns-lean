module

public import ANNS.ChapterIII.CartanDomain
public import ANNS.ChapterIII.DomainComparison
public import ANNS.ChapterIII.ExhaustionLevels

/-! # ANNS III.2.148. Compact inverse images and the holomorphic hull of a compact trace -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
open Set ANNS.ChapterIII.ComplexTangent

namespace ANNS.ChapterIII.Bumping.Runge

variable {X : Type} [TopologicalSpace X] {U : Opens X} {K : Set X}

theorem compact_preimage (k : IsCompact K) (m : K ⊆ U) :
    IsCompact ((Subtype.val : U → X) ⁻¹' K) := by
  apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
  rwa [image_preimage_eq_of_subset (show K ⊆ range (Subtype.val : U → X) from
    fun x hx => ⟨⟨x,m hx⟩,rfl⟩)]

end ANNS.ChapterIII.Bumping.Runge

namespace ANNS.ChapterIII.Cartan.Radial

variable {n : ℕ} {Ω : Opens (H n)}

abbrev carrier (K : Set Ω) := (Subtype.val : Ω → H n) '' K
abbrev hull (K : Set Ω) := (Oka.Stein.manifold (H n) Ω).hull K

end ANNS.ChapterIII.Cartan.Radial
