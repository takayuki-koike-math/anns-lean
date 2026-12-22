module

public import ANNS.ChapterIII.ParallelCompact

/-! # ANNS III.2.71–72. Tests for sets on all clopen summands -/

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

theorem Family.subset (h : ∀ i, (P.enter i).val.base ⁻¹' W ⊆ (P.enter i).val.base ⁻¹' U) :
    W ⊆ U := by
  intro x hx
  obtain ⟨i,y,rfl⟩ := P.covered x
  exact h i hx

theorem Family.set_ext (h : ∀ i, (P.enter i).val.base ⁻¹' W = (P.enter i).val.base ⁻¹' U) :
    W = U :=
  Subset.antisymm (P.subset fun i => (h i).le) (P.subset fun i => (h i).ge)

def Family.assemble (D : ∀ i, Set (P.obj i).space) : Set P.total.space :=
  ⋃ i, (P.enter i).val.base '' D i

theorem Family.slice (D : ∀ i, Set (P.obj i).space) (i : ι) :
    (P.enter i).val.base ⁻¹' P.assemble D = D i := by
  ext x
  constructor
  · intro hx
    obtain ⟨j,y,hy,he⟩ := mem_iUnion.mp hx
    have e := congrArg P.index he
    rw [P.index_enter,P.index_enter] at e
    subst j
    exact (embedding (P.enter i)).injective he ▸ hy
  intro hx
  exact mem_iUnion.mpr ⟨i,x,hx,rfl⟩

theorem Family.reassemble (A : Set P.total.space) :
    P.assemble (fun i => (P.enter i).val.base ⁻¹' A) = A :=
  P.set_ext fun i => P.slice _ i

theorem Family.pull (V : Set Q.total.space) (i : ι) :
    (P.enter i).val.base ⁻¹' ((P.map Q f).val.base ⁻¹' V) =
      (f i).val.base ⁻¹' ((Q.enter i).val.base ⁻¹' V) := by
  ext x
  simp only [mem_preimage,P.map_point]

theorem Family.pull_assemble (D : ∀ i, Set (Q.obj i).space) :
    (P.map Q f).val.base ⁻¹' Q.assemble D =
      P.assemble (fun i => (f i).val.base ⁻¹' D i) := by
  apply P.set_ext
  intro i
  rw [P.pull,P.slice,Q.slice]

theorem Family.dense_iff :
    Dense W ↔ ∀ i, Dense ((P.enter i).val.base ⁻¹' W) := by
  constructor
  · exact fun h i => h.preimage (embedding (P.enter i)).isOpenMap
  intro h x
  obtain ⟨i,y,rfl⟩ := P.covered x
  exact (embedding (P.enter i)).continuous.closure_preimage_subset W (h i y)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel
