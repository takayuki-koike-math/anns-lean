module

public import ANNS.ChapterIII.FunctionPrincipalIdeal

/-! # ANNS III.2.57 and III.2.71. The zero set of the pullback and the proper map over an ambient open set. -/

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

namespace GradientBridge

open Crossings Principal Along ANNS.ChapterIII ANNS.ChapterIII.Gradient

variable {F : H n → ℂ} {a : H n}

variable (hf : AnalyticOnNhd ℂ F (D : Set (H n)))

theorem pulled_value (π : R ⟶ model D) (q : R.space) :
    R.germValue q (globalGerm R q (LocalCoordinates.pull π (sectionOf hf))) =
      F (π.val.base q).val :=
  (value_pull π q _).trans (section_value hf _)

theorem pulled_zeros (π : R ⟶ model D) :
    zeros (Along.Family.ofSection R (LocalCoordinates.pull π (sectionOf hf))) =
      π.val.base ⁻¹' (principal hf).support := by
  ext q
  rw [mem_preimage,principal_support,← pulled_value hf π q]
  exact (R.germValue_eq_zero q _).symm

theorem resolved_chart (π : R ⟶ model D)
    (hc : Simple R (π.val.base ⁻¹' (principal hf).support)) (hz : F (π.val.base x).val = 0) :
    NormalChart (fun p ↦ (π.val.base p).val) F x := by
  apply normal_chart π _ (pulled_value hf π)
  rw [pulled_zeros]
  exact hc.1.2 x ((principal_support hf _).mpr hz)

variable {U : Opens (model D).space}

theorem resolved_at (p : D) (hp : p ∈ U) (hz : F p.val = 0)
    (π : T ⟶ (model D).restrict U) (h : LogResolution (restrict (principal hf) U) π) :
    ResolvedAt F p.val := by
  let V : Opens (H n) := ⟨Subtype.val '' (show Set D from U.carrier),D.isOpen.isOpenMap_subtypeVal _ U.isOpen⟩
  let e : U ≃ₜ V := Topology.IsEmbedding.subtypeVal.homeomorphImage (show Set D from U.carrier)
  let ρ : T.space → V := e ∘ π.val.base
  refine ⟨V,⟨p,hp,rfl⟩,T.space.toTopCat,ρ,e.isProperMap.comp h.proper.proper,
    fun y _ ↦ e.surjective.comp h.proper.onto y,?_⟩
  intro x hx
  have hc := h.principal.normal
  rw [restrict_support] at hc
  exact resolved_chart hf (π ≫ inclusion (model D) U) hc ((congrArg F hx).trans hz)

end GradientBridge

end Resolution

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
