module

public import ANNS.ChapterIII.PointModification
public import ANNS.ChapterIII.FiniteExceptionalSets

/-! # ANNS III.2.69. Proper modifications off finitely many values, point blow-ups and iteration. -/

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

/-- Includes composites of point blow-ups. The set of exceptional values may be enlarged. -/
def FiniteModification (φ : T ⟶ R) : Prop := ∃ A : Set R.space, A.Finite ∧ Over φ A

theorem FiniteModification.proper (f : FiniteModification φ) : ProperModification φ :=
  let ⟨A,_,h⟩ := f
  ⟨A,h⟩

theorem FiniteModification.comp (g : FiniteModification ψ) (f : FiniteModification φ) :
    FiniteModification (ψ ≫ φ) :=
  let ⟨_,ha,h⟩ := f
  let ⟨_,hb,k⟩ := g
  ⟨_,ha.union (hb.image _),k.comp_finite h hb⟩

theorem identity_over (h : IsComplexSpace R) (hr : Reduced R) : Over (𝟙 R) ∅ := by
  have hi : LocallyRingedSpace.IsOpenImmersion (𝟙 R : R ⟶ R).val := iso_open (Iso.refl R)
  refine ⟨h,h,hr,hr,isProperMap_id,Function.surjective_id,empty_analytic _,?_,
    R,𝟙 R,hi,?_,by rw [Category.id_comp]; exact hi⟩
  · rw [compl_empty,preimage_univ]
    exact dense_univ
  rw [compl_empty,preimage_univ]
  exact Set.range_id

theorem FiniteModification.identity (h : IsComplexManifold R) : FiniteModification (𝟙 R) :=
  ⟨_,finite_empty,identity_over (example_2_31_i h) (Components.manifold_reduced h)⟩

open PointBlowup

theorem blowdown_over (h : IsComplexManifold R) (hp : h.chart.dimension x = n+1) :
    Over (blowdown h hp) {x} := by
  let := h.hausdorff
  let := h.countable
  have f := point_over (origin h hp)
  obtain ⟨L,i,hi,he,hf⟩ := f.away
  have := iso_open h.chart.identification
  refine ⟨f.source,example_2_31_i h,f.sourceReduced,Components.manifold_reduced h,
    f.proper,f.onto,one_analytic (example_2_31_i h) x,f.dense,L,i,hi,he,?_⟩
  unfold blowdown
  rw [← Category.assoc]
  exact comp_open _ _

theorem FiniteModification.blowup (h : IsComplexManifold R) (hp : h.chart.dimension x = n+1) :
    FiniteModification (blowdown h hp) :=
  ⟨_,finite_singleton x,blowdown_over h hp⟩

end Modification

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
