module

public import ANNSUedaBridge.UedaComparisonSplitting

/-! # ANNS IV.6.4–5. The comparison bundle detects unitary flatness on a smaller open set. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open ANNS.AlgebraicTopology ANNS.LineClass ANNS.CousinData ANNS.CousinData.Flat
open Potentials FlatLines OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open ANNS.ChapterII.Transition FlatClass FlatClass.Extension
open scoped Classical
namespace ComparisonLine
attribute [local instance] has_ext
variable {R T : LocRingSpC} {X : TopCat.{0}} {Z : Set X}
set_option maxHeartbeats 440000
set_option maxRecDepth 5500
variable {Y : TopCat.{0}}
open LocRingSpC
attribute [local instance] OpenLift.incl_open
variable {S : LocRingSpC} {U V W : Opens R.space}

variable (f : T ⟶ R)
open SpaceBundle
variable {f}

variable {l : Pic T}
open CategoryTheory.Limits
attribute [local instance] preserves

open Descent

theorem flat_near (u : base f ⊆ (U : Set R.space)) (L : Inv (R.restrict U)) :
    germ u (cl L) ∈ flatGerms f ↔
      ∃ (V : Opens R.space) (_ : base f ⊆ (V : Set R.space)) (i : V ≤ U),
        unitaryLine (back (nest i) L) := by
  constructor
  · rintro ⟨V,h,a,e⟩
    obtain ⟨W,k,j,i,b⟩ := (germ_eq _ _ _ _).mp e
    refine ⟨W,k,i,(unitary_iff _).mpr ⟨restrict (X:=R.space.toTopCat) j a,?_⟩⟩
    exact (nest_phase j a).symm.trans (b.trans (pull_cl (nest i) L))
  rintro ⟨V,h,i,t⟩
  obtain ⟨a,e⟩ := (unitary_iff _).mp t
  exact ⟨V,h,a,by rw [e,← pull_cl];exact germ_shrink h i _⟩

theorem trivial_on_neighborhood (u : base f ⊆ (U : Set R.space)) (L : Inv (R.restrict U)) :
    germ u (cl L) = 0 ↔
      ∃ (V : Opens R.space) (_ : base f ⊆ (V : Set R.space)) (i : V ≤ U),
        Nonempty ((back (nest i) L).val ≅ (neutral (R.restrict V)).val) := by
  rw [← map_zero (germ u),germ_eq]
  constructor
  · rintro ⟨V,h,i,j,e⟩
    exact ⟨V,h,i,(trivial _).mp ((pull_cl _ _).symm.trans (e.trans (map_zero _)))⟩
  rintro ⟨V,h,i,e⟩
  exact ⟨V,h,i,i,(pull_cl _ _).trans (((trivial _).mpr e).trans (map_zero _).symm)⟩

variable [CompactSpace T.space] [T3Space R.space]
    (h : IsComplexSpace T) (i : Injective f.val.base)
include h i

theorem ueda_trivial_iff (u : base f ⊆ (U : Set R.space)) (L : Inv (R.restrict U))
    (t : unitaryLine (centerLine u L)) :
    definition_6_5 h i (input u L t) = 0 ↔
      ∃ (V : Opens R.space) (_ : base f ⊆ (V : Set R.space)) (j : V ≤ U),
        unitaryLine (back (nest j) L) :=
  (trivial_iff h i _).trans (flat_near u L)

end ComparisonLine
end
end ANNS.ChapterIV.JetTopology
