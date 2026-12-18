module

public import ANNS.ChapterIII.ManifoldQuotients

/-! # ANNS III.2.31. Ideals determined by stalks, including the unit locus outside the support -/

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

namespace DefiningIdeal

variable (J : DefiningIdeal R)

theorem ext_open {K : DefiningIdeal R} (h : ∀ D, J.onOpen D = K.onOpen D) : J = K := by
  rcases J with ⟨A⟩
  rcases K with ⟨B⟩
  congr 1
  ext D s
  exact SetLike.ext_iff.mp (h D.unop) s

theorem ext_stalk {K : DefiningIdeal R} (h : ∀ p, J.atPoint p = K.atPoint p) : J = K := by
  apply J.ext_open
  intro D
  refine Ideal.ext (fun s ↦ ?_)
  rw [J.onOpen_iff,K.onOpen_iff]
  simp only [h]

theorem ext_on_support {K : DefiningIdeal R} (he : J.support = K.support)
    (h : ∀ p ∈ J.support, J.atPoint p = K.atPoint p) : J = K := by
  apply J.ext_stalk
  intro p
  by_cases hp : p ∈ J.support
  · exact h p hp
  rw [J.off_support hp,K.off_support (he ▸ hp)]

end DefiningIdeal

end ANNS.ChapterIII.ComplexGeometry
