module

public import ANNS.ChapterIII.StrictTransform

/-! # ANNS III.2.70. Closure outside the centre removes precisely the components contained in its inverse image. -/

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


theorem closure_complement (h : IsComplexSpace R) (ha : AnalyticSubset R A)
    (hb : AnalyticSubset R B) :
    closure (B \ A) = ⋃ P : {P : components R B // ¬ P.val ⊆ A}, P.val.val ∧
      AnalyticSubset R (closure (B \ A)) := by
  let I := {P : components R B // ¬ P.val ⊆ A}
  let v : I → Set R.space := fun p ↦ p.val.val
  have hf : LocallyFinite v :=
    (locally_finite h hb).comp_injective (show Function.Injective
      (Subtype.val : I → components R B) from Subtype.val_injective)
  have hs : AnalyticSubset R (⋃ p : I, v p) :=
    Weil.locally_finite_union h v hf (fun p ↦ p.val.property.1.1)
  suffices e : closure (B \ A) = ⋃ p : I, v p from ⟨e,e.symm ▸ hs⟩
  apply Set.Subset.antisymm
  · apply closure_minimal _ (analytic_closed hs)
    rintro z ⟨hz,hn⟩
    obtain ⟨C,hc,he⟩ := mem_sUnion.mp ((cover h hb).ge hz)
    exact mem_iUnion.mpr ⟨⟨⟨C,hc⟩,fun e ↦ hn (e he)⟩,he⟩
  exact iUnion_subset fun p ↦
    (p.val.property.1.2.1.dense h p.val.property.1.1 ha p.property).ge.trans
      (closure_mono (sdiff_subset_sdiff_left p.val.property.1.2.2))

theorem strict_analytic (φ : T ⟶ R) (h : IsComplexSpace T) (ha : AnalyticSubset R A)
    (hb : AnalyticSubset R B) : AnalyticSubset T (strict φ A B) :=
  (closure_complement h (analytic_preimage ha φ) (analytic_preimage hb φ)).2

theorem strict_reduced (φ : T ⟶ R) (h : IsComplexSpace T) (ha : AnalyticSubset R A)
    (hb : AnalyticSubset R B) :
    let K := vanishing T (strict φ A B)
    K.support = strict φ A B ∧ IsComplexSpace K.object ∧ Reduced K.object := by
  obtain ⟨he,hk,hr,_⟩ := Reduction.canonical h (strict_analytic φ h ha hb)
  exact ⟨he,hk,hr⟩

end Modification

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
