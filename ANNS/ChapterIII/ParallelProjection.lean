module

public import ANNS.ChapterIII.ParallelPartition

/-! # ANNS III.2.71–72. Passing from the coproduct projection to the original base -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2250000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
open Modification IdentityGluing Cartier Cartier.Pullback
open ANNS.ChapterIII.Coherence
open StrictBlowup Reduction Crossings
attribute [local instance] OpenLift.incl_open IdentityGluing.Square.immersion
variable {R T S L G : LocRingSpC} {ι : Type} {n k : ℕ}
variable {π : T ⟶ R} {Z : Set R.space}

attribute [local instance] Family.open_enter
variable (P : Family ι R) (Q : Family ι S)

variable (f : ∀ i, P.obj i ⟶ Q.obj i) {W U : Set P.total.space} {V : Set Q.total.space}

def Family.toBase : P.total ⟶ S := P.map Q f ≫ Q.projection

theorem Family.enter_base (i : ι) :
    P.enter i ≫ P.toBase Q f = f i ≫ Q.proj i := by
  rw [Family.toBase,← Category.assoc,P.enter_map,Category.assoc,Q.enter_projection]

theorem Family.base_point (i : ι) (p : (P.obj i).space) :
    (P.toBase Q f).val.base ((P.enter i).val.base p) = (Q.proj i).val.base ((f i).val.base p) :=
  IdentityGluing.map_comp _ _ (P.enter_base Q f i) p

theorem Family.square_on (a : Q.Partition) (i : ι) :
    Nonempty (Square (Q.proj i) (f i) (P.toBase Q f)) := by
  refine ⟨P.enter i,P.open_enter i,P.enter_base Q f i,?_⟩
  ext x
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨_,(P.base_point Q f i p).symm⟩
  obtain ⟨j,p,rfl⟩ := P.covered x
  rw [mem_preimage,P.base_point]
  rintro ⟨y,e⟩
  have he := a.apart i j y _ e
  subst j
  exact mem_range_self _

theorem Family.projection_slice (Z : Set R.space) (i : ι) :
    (P.enter i).val.base ⁻¹' (P.projection.val.base ⁻¹' Z) = (P.proj i).val.base ⁻¹' Z := by
  ext x
  simp only [mem_preimage,P.project]

theorem Family.base_slice (A : Set S.space) (i : ι) :
    (P.enter i).val.base ⁻¹' ((P.toBase Q f).val.base ⁻¹' A) =
      (f i).val.base ⁻¹' ((Q.proj i).val.base ⁻¹' A) := by
  ext x
  simp only [mem_preimage,P.base_point]

variable [Countable ι] {A : Set S.space}

theorem Family.simple_on
    (b : ∀ i, Simple (P.obj i) ((f i).val.base ⁻¹' ((Q.proj i).val.base ⁻¹' A))) :
    Simple P.total ((P.toBase Q f).val.base ⁻¹' A) := by
  apply P.simple
  intro i
  rw [P.base_slice]
  exact b i

theorem Family.tower_on (a : Q.Partition) (h : IsComplexSpace S) (hr : Reduced S)
    (ha : AnalyticSubset S A) (hd : Dense Aᶜ)
    (b : ∀ i, Nonempty (Tower (f i) ((Q.proj i).val.base ⁻¹' A))) :
    Nonempty (Tower (P.toBase Q f) A) := by
  have m := Q.projection_over a h hr
  have c (i : ι) : Nonempty (Tower (f i)
      ((Q.enter i).val.base ⁻¹' (Q.projection.val.base ⁻¹' A))) := by
    rw [Q.projection_slice]
    exact b i
  let u := P.tower Q (fun i => (c i).some) (analytic_preimage ha Q.projection)
    (m.dense_preimage hd)
  exact ⟨Prefix.prepend u (.inl m)⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel
