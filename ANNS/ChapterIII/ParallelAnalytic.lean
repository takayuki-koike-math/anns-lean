module

public import ANNS.ChapterIII.ParallelSlices

/-! # ANNS III.2.71–72. Analyticity and smooth centres detected on summands -/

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

theorem Family.analytic (h : IsComplexSpace P.total)
    (a : ∀ i, AnalyticSubset (P.obj i) ((P.enter i).val.base ⁻¹' W)) :
    AnalyticSubset P.total W := by
  apply Branches.analytic_all.mpr
  intro x
  obtain ⟨i,p,rfl⟩ := P.covered x
  exact GradientGraph.analytic_of_open h (space_out (P.enter i) h) (P.enter i)
    (Branches.analytic_germ (a i) p)

theorem Family.smooth (h : IsComplexSpace P.total)
    (a : ∀ i, Smooth (P.obj i) ((P.enter i).val.base ⁻¹' W)) :
    Smooth P.total W := by
  refine ⟨P.analytic h (fun i => (a i).1),?_⟩
  intro x hx
  obtain ⟨i,p,rfl⟩ := P.covered x
  obtain ⟨n,hn⟩ := (a i).2 p hx
  exact ⟨n,(SmoothLocus.open_iff (P.enter i) W).mpr hn⟩

theorem Family.analytic_range (h : IsComplexSpace P.total) (i : ι) :
    AnalyticSubset P.total (range (P.enter i).val.base) ∧
      AnalyticSubset P.total (range (P.enter i).val.base)ᶜ := by
  have e (j : ι) : (P.enter j).val.base ⁻¹' range (P.enter i).val.base =
      if j = i then Set.univ else ∅ := by
    ext x
    simp only [mem_preimage,P.mem_range,P.index_enter]
    split <;> simp_all
  constructor <;> apply P.analytic h <;> intro j
  · rw [e]
    split
    · exact all_analytic _
    · exact empty_analytic _
  rw [preimage_compl,e]
  split
  · rw [compl_univ]
    exact empty_analytic _
  rw [compl_empty]
  exact all_analytic _

theorem Family.in_summand (h : IsComplexSpace P.total)
    (a : Components.Irreducible P.total W) {i : ι} {p : (P.obj i).space}
    (hp : (P.enter i).val.base p ∈ W) : W ⊆ range (P.enter i).val.base := by
  obtain ⟨b,c⟩ := P.analytic_range h i
  exact (a.2 _ _ b c (by simp)).resolve_right (fun hc => hc hp (mem_range_self p))

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel
