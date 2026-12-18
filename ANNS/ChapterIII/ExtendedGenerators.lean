module

public import ANNS.ChapterIII.ExtendedOperations
public import ANNS.ChapterIII.IdealGenerators

/-! # ANNS III.2.71. Explicit local generators, finite generation and coherence of the extended ideal. -/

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

theorem map_generated (φ : T ⟶ R) (s : Fin m → Sections R.space U) (y : T.space)
    (hy : y ∈ pre φ U) :
    Ideal.map (sharp φ y) (generatedAt (R := R) s (x := φ.val.base y) hy) =
      generatedAt (R := T) (fun i ↦ read φ (le_refl (pre φ U)) (s i)) hy := by
  rw [generatedAt,Ideal.map_span,← Set.range_comp,generatedAt]
  simp only [germ_read,Function.comp_def]

theorem extend_finite (φ : T ⟶ R) (h : LocallyFinitelyGenerated I.asModule) :
    LocallyFinitelyGenerated (extendIdeal φ I).asModule := by
  apply ((extendIdeal φ I).finite_iff).mpr
  intro y
  obtain ⟨U,hu,m,s,hs⟩ := I.finite_iff.mp h (φ.val.base y)
  refine ⟨pre φ U,hu,m,fun i ↦ read φ (le_refl (pre φ U)) (s i),fun z hz ↦ ?_⟩
  rw [extended_stalk,hs _ hz,map_generated φ s z hz]

theorem extend_coherent (φ : T ⟶ R) (g : IsComplexSpace T) (h : I.IsCoherent) :
    (extendIdeal φ I).IsCoherent :=
  g.coherent.sub (extendIdeal φ I).sub.ι (extend_finite φ h.1)

theorem one_generator (φ : T ⟶ R) {a : Sections R.space U} {y : T.space}
    (hy : y ∈ pre φ U)
    (ha : I.atPoint (φ.val.base y) = Ideal.span {germAt R hy a}) :
    (extendIdeal φ I).atPoint y =
      Ideal.span {germAt T hy (read φ (le_refl (pre φ U)) a)} := by
  rw [extended_stalk,ha,Ideal.map_span,Set.image_singleton,germ_read]

end Resolution

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
