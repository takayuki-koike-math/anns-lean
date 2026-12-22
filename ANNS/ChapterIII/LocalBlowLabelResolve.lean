module

public import ANNS.ChapterIII.LocalBlowLabelLower

/-! # ANNS III.2.71–72. Resolving a selected analytic part without modifying the others -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1560000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC} {n m : ℕ}
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
attribute [local instance] OpenLift.incl_open IdentityGluing.Square.immersion
variable {G N Q P : LocRingSpC} {d k : ℕ} {ι : Type}
variable {π : G ⟶ R} {i : T ⟶ R} {ρ : S ⟶ T} {b : L ⟶ R}
variable {ψ : N ⟶ G} {j : L ⟶ T} {φ : Q ⟶ L} {σ : N ⟶ T}
variable {U V : Opens R.space} {W K Z : Set R.space} {A B : Set T.space}
variable {X : Set G.space}
open Reduction OpenRestriction PointPrincipal Crossings
open Monomial.Separation Parallel
open ANNS.ChapterIII.Coherence
open StrictBlowup RegularCenter

attribute [local instance] Parallel.Family.open_enter
variable {F : Parallel.Family ι R}
open Monomial Monomial.LocalCrossing
open Depth
variable {C : Set R.space} {x : R.space} {y : T.space}

open Branches IdentityGluing.Neighbourhoods
variable {Y H : Set R.space}

theorem center_singular (h : IsComplexSpace R) (c : AnalyticSubset R C) :
    AnalyticSubset R (singularPart R C) :=
  IdealComparison.image_analytic _ _ (theorem_2_163 h c).1
    (SingularLocus.analytic (canonical h c).2.1)

theorem center_regular (c : AnalyticSubset R C) :
    SmoothOutside R C (singularPart R C) := by
  intro x hx e
  rw [parts c] at e
  exact SmoothLocus.regularPart_iff.mp (Classical.byContradiction fun b => e ⟨hx,b⟩)

/-- Prepare an arbitrary analytic center whose singularities belong to
the exceptional part, then blow up its smooth strict transform. -/
theorem prepare_center (h : IsComplexSpace R) (hr : Reduced R)
    (a : CompactAnalyticParts R W) (z : AnalyticSubset R Z) (d : Dense Zᶜ)
    (u : AnalyticSubset R C) (l : C ⊆ Z) (b : singularPart R C ⊆ W) :
    ∃ (G : LocRingSpC) (π : G ⟶ R) (N : LocRingSpC) (ψ : N ⟶ G),
      Nonempty (Tower π (singularPart R C)) ∧ Over π (singularPart R C) ∧
      Stage ψ (strict π (singularPart R C) C) ∧ Over (ψ ≫ π) Z := by
  have w := center_singular h u
  have c : singularPart R C ⊆ Z := by rw [parts u]; exact sdiff_subset.trans l
  have t := a.split h b w
  obtain ⟨G,π,v,g⟩ := t.prepare_all h hr w (d.mono (compl_subset_compl.mpr c))
    u (center_regular u)
  have p := v.modification
  have m : strict π (singularPart R C) C ⊆ π.val.base ⁻¹' Z :=
    (strict_subset π _ (analytic_closed u)).trans (preimage_mono l)
  have q := (p.dense_preimage d).mono (compl_subset_compl.mpr m)
  obtain ⟨N,ψ,s,_⟩ := StrictBlowup.Gluing.stage p.source p.sourceReduced g q
  exact ⟨G,π,N,ψ,t.tower v,p,s,s.over.comp p z d c m⟩

theorem Label.support (v : Label R W Y n) (h : IsComplexSpace R)
    (z : AnalyticSubset R Z) : AnalyticSubset R (Y ∩ Z) :=
  Marked.Samuel.analytic_pair h v.analytic z

/-- Clear the selected points outside W. Even the auxiliary blowups
are required to have center over the selected analytic part. -/
theorem Label.resolve (v : Label R W Y n) (h : IsComplexSpace R) (hr : Reduced R)
    (a : CompactAnalyticParts R W) (z : AnalyticSubset R Z)
    (d : Dense Zᶜ) (l : singular R ⊆ Z) :
    ∃ (G : LocRingSpC) (π : G ⟶ R), Nonempty (Series π (Y ∩ Z) n) ∧
      ∀ x ∈ singular G, π.val.base x ∈ Y → π.val.base x ∈ W := by
  induction n generalizing R with
  | zero =>
    exact ⟨R,𝟙 R,⟨.one (Tower.identity h hr _)⟩,fun _ => v.zero h hr⟩
  | succ n ih =>
    have u := v.center h
    have c : Y ∩ iterSing R n ⊆ Y ∩ Z :=
      inter_subset_inter_right Y ((iterSing_sub h n).trans l)
    obtain ⟨G,π,N,ψ,⟨t⟩,p,s,m⟩ := prepare_center h hr a (v.support h z)
      (d.mono (compl_subset_compl.mpr inter_subset_right)) u c (v.bad_subset h hr)
    have g : singular N ⊆ (ψ ≫ π).val.base ⁻¹' Z := by
      intro x hx
      by_contra e
      have r : (ψ ≫ π).val.base x ∉ Y ∩ Z := fun f => e f.2
      exact e (l ((LocalCrossing.singular_off m r).mp hx))
    obtain ⟨Q,f,⟨r⟩,k⟩ := ih (v.lower p s) m.source m.sourceReduced
      (a.pull _ m.source h m.proper) (analytic_preimage z _) (m.dense_preimage d) g
    have b : singularPart R (Y ∩ iterSing R n) ⊆ Y ∩ Z := by
      rw [parts u]
      exact sdiff_subset.trans c
    exact ⟨Q,f ≫ ψ ≫ π,Series.after_stage t s r b
      ((strict_subset π _ (analytic_closed u)).trans (preimage_mono c)),k⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups
