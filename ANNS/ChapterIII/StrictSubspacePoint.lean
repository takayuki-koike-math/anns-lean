module

public import ANNS.ChapterIII.StrictSubspaceExistence

/-! # ANNS III.2.71–72. Restriction and globalization for a single point -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC}
open Modification Cartier Cartier.Pullback LocalEquation Crossings Components
open IdentityGluing.OpenRestriction PointPrincipal
open scoped ENat
attribute [local instance] OpenLift.incl_open
variable {π : T ⟶ R} {ρ : S ⟶ T} {i : T ⟶ R}
    {W Z E G : Set R.space} {A : Set T.space} {x : R.space} {y : T.space}
    {n m k : ℕ} {I : DefiningIdeal R}
open PointBlowup ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.Coherence IdentityGluing
open QuotientCoherence (germAt germAt_res local_relations)
open scoped nonZeroDivisors
variable {U V : Opens R.space} {f g : T ⟶ R} {J : DefiningIdeal T}
variable {c : S ⟶ R} {b : L ⟶ T} {q : L ⟶ S}

def HasPoint (R : LocRingSpC) (x : R.space) : Prop :=
  ∃ (T : LocRingSpC) (π : T ⟶ R),
    Over π {x} ∧ BlowsUp (vanishing R {x}) π

theorem HasPoint.stage (a : HasPoint R x) :
    ∃ (T : LocRingSpC) (π : T ⟶ R),
      Stage π {x} ∧ BlowsUp (vanishing R {x}) π := by
  obtain ⟨T,π,k,b⟩ := a
  exact ⟨T,π,.universal k (point_smooth k.target x) b,b⟩

theorem fiber_eq (i : T ⟶ R) (hi : Function.Injective i.val.base) (y : T.space) :
    i.val.base ⁻¹' {i.val.base y} = ({y} : Set T.space) := by
  ext z
  exact hi.eq_iff

theorem HasPoint.closed (hf : ClosedEmbedding.Presentation i)
    (h : IsComplexSpace T) (hr : Reduced T) (hw : AnalyticSubset R (range i.val.base))
    (hd : Dense ({y} : Set T.space)ᶜ) (a : HasPoint R (i.val.base y)) :
    HasPoint T y := by
  obtain ⟨L,φ,b,d⟩ := a
  have he := fiber_eq i hf.closed.injective y
  have hk := restrict_center b d hf rfl h hr hw
    (singleton_subset_iff.mpr ⟨y,rfl⟩) (by rwa [preimage_compl,he])
  dsimp only at hk
  rw [he] at hk
  obtain ⟨q,_,u,v⟩ := hk
  exact ⟨_,q,u,v⟩

theorem HasPoint.extend (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (h : IsComplexSpace R) (hr : Reduced R) (a : HasPoint T y) :
    HasPoint R (i.val.base y) := by
  obtain ⟨L,φ,b,d⟩ := a
  have he := fiber_eq i (embedding i).injective y
  obtain ⟨G,π,g,b',_⟩ := extend_universal (ρ := φ) i h hr (point_smooth h (i.val.base y)).1
    (singleton_subset_iff.mpr ⟨y,rfl⟩) (by rwa [he]) (by rwa [he])
  exact ⟨G,π,g,b'⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup
