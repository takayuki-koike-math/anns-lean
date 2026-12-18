module

public import ANNS.ChapterIII.LogResolution

/-! # ANNS III.2.71. The identity resolves invertible ideals with SNC support, in particular the unit ideal. -/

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

namespace Resolution

open LocRingSpC Modification Cartier Cartier.Pullback

attribute [local instance] OpenLift.incl_open

variable {S L : LocRingSpC} {φ : T ⟶ R} {ψ : S ⟶ T} {I : DefiningIdeal R}

open Crossings Twist

theorem coherent_of_invertible (h : IsComplexSpace R) (hi : Modules.Invertible I.asModule) :
    I.IsCoherent := by
  obtain ⟨D,hD,rfl⟩ := (invertible_iff_cartier.mp hi).exists
  exact ideal_coherent h hD

theorem nonzero_of_invertible (hi : Modules.Invertible I.asModule) : NonzeroOnComponents I :=
  fun p ↦ ⟨p,mem_connectedComponent,nonzero_stalk hi p⟩

theorem identity_resolution (h : IsComplexManifold R) (hi : Modules.Invertible I.asModule)
    (hn : Simple R I.support) : LogResolution I (𝟙 R) := by
  have hs := example_2_31_i h
  have hf := (coherent_of_invertible hs hi).1
  exact resolve_of_steps (analytic_support I hf) ((nonzero_of_invertible hi).dense h hf)
    h (Steps.identity hs (Components.manifold_reduced h) _)
      ⟨by rwa [extend_id],hn⟩

theorem resolves_snc (h : IsComplexManifold R) {D : Cartier.Divisor R}
    (hD : Effective D) (hn : HasSNC (toWeil h D)) :
    LogResolution (ideal hD) (𝟙 R) :=
  identity_resolution h (ideal_rank _) (by rw [support_weil h];exact hn.2)

theorem unit_resolution (h : IsComplexManifold R) :
    LogResolution (unitIdeal R) (𝟙 R) ∧
      DefinesIdeal (extendIdeal (𝟙 R) (unitIdeal R)) (1 : Cartier.Divisor R) ∧
      toWeil h (1 : Cartier.Divisor R) = 0 := by
  exact ⟨identity_resolution h (unit_invertible R) (by rw [unit_support];exact simple_empty h),
    ⟨effective_one R,by rw [extend_id,ideal_one]⟩,toWeil_one h⟩

theorem zero_excluded (φ : T ⟶ R) [Nonempty R.space] :
    ¬ LogResolution (DefiningIdeal.zero R) φ :=
  fun h ↦ zero_not_invertible (φ := φ) ⟨_,h.proper⟩ h.principal.invertible

end Resolution

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
