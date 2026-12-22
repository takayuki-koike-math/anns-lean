module

public import ANNS.ChapterIII.ParallelAnalytic

/-! # ANNS III.2.71–72. Global irreducible components and simple normal crossings -/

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

open Components

theorem Family.component (h : IsComplexSpace P.total) (hw : AnalyticSubset P.total W)
    (a : U ∈ components P.total W) {i : ι} {p : (P.obj i).space}
    (hp : (P.enter i).val.base p ∈ U) :
    (P.enter i).val.base ⁻¹' U ∈ components (P.obj i) ((P.enter i).val.base ⁻¹' W) := by
  let B := range (P.enter i).val.base
  have hs : U ⊆ B := P.in_summand h a.1.2.1 hp
  have hb : AnalyticSubset P.total (W ∩ B) := by
    exact Branches.analytic_all.mpr fun x => Branches.germs_inter h
      (Branches.analytic_germ hw x) (Branches.analytic_germ (P.analytic_range h i).1 x)
  have hc : U ∈ components P.total (W ∩ B) := by
    refine ⟨⟨a.1.1,a.1.2.1,subset_inter a.1.2.2 hs⟩,?_⟩
    intro D hd he
    exact a.2 ⟨hd.1,hd.2.1,hd.2.2.trans inter_subset_left⟩ he
  have e : (P.enter i).val.base ⁻¹' (W ∩ B) = (P.enter i).val.base ⁻¹' W := by
    ext x
    simp [B]
  rw [← e]
  exact component_in (P.enter i) h hb inter_subset_right hc

theorem Family.simple [Countable ι] (a : ∀ i,
    Simple (P.obj i) ((P.enter i).val.base ⁻¹' W)) : Simple P.total W := by
  have h := P.manifold (fun i => (a i).1.1.1)
  have k := example_2_31_i h
  have hw := P.analytic k (W := W) (fun i => (a i).1.1.2.1)
  refine ⟨⟨⟨h,hw,?_⟩,?_⟩,?_⟩
  · intro x hx
    obtain ⟨i,y,rfl⟩ := P.covered x
    rw [codim_open (P.enter i)]
    exact (a i).1.1.2.2 y hx
  · intro x hx
    obtain ⟨i,y,rfl⟩ := P.covered x
    exact NormalAt.open_image (P.enter i) ((a i).1.2 y hx)
  intro D hd x hx
  obtain ⟨i,y,rfl⟩ := P.covered x
  have hc := P.component k hw hd (i := i) (p := y) hx
  obtain ⟨n,hn⟩ := (a i).2 _ hc y hx
  exact ⟨n,(SmoothLocus.open_iff (P.enter i) D).mpr hn⟩

theorem Family.simple_iff [Countable ι] :
    Simple P.total W ↔ ∀ i, Simple (P.obj i) ((P.enter i).val.base ⁻¹' W) :=
  ⟨fun h i => OpenRestriction.simple (P.enter i) h,P.simple⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel
