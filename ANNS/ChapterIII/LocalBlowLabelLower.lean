module

public import ANNS.ChapterIII.LocalBlowLabel

/-! # ANNS III.2.71–72. Lowering the branch bound on one selected part -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1530000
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

/-- A local drop in the number of branches only uses the germ of the
center on the indicated open. Neither bound is required elsewhere. -/
theorem lower_on (p : Over π Z) (s : Stage ψ (strict π Z C))
    (u : AnalyticSubset R C)
    (outside : ∀ x ∈ U, x ∉ Z)
    (good_on : ∀ x ∈ U, LocalPresentation R x ∧ Depth.count R x ≤ n+2)
    (center_on : ∀ x ∈ U, x ∈ C ↔ x ∈ iterSing R n) :
    NCOff N ((ψ ≫ π).val.base ⁻¹' (U : Set R.space)ᶜ) n := by
  let i := inclusion G (preOpen π U)
  have good (x : (G.restrict (preOpen π U)).space) :
      LocalPresentation R ((i ≫ π).val.base x) ∧ Depth.count R ((i ≫ π).val.base x) ≤ n+2 :=
    good_on _ x.property
  have l (x) : (i ≫ π).val.base x ∉ Z := fun t => outside _ x.property t
  let _ := p.away.test i l
  have g := space_out (i ≫ π) p.target
  have k : NC (G.restrict (preOpen π U)) := by
    apply (LocalCrossing.open_iff p.target p.targetReduced (i ≫ π)).mpr
    rintro _ ⟨y,rfl⟩
    exact (good y).1
  have v : Bounded (G.restrict (preOpen π U)) (n+2) := by
    intro y
    rw [← count_open (i ≫ π) p.target g]
    exact (good y).2
  obtain ⟨S,ρ,⟨D⟩⟩ := inverse_image i ψ
  have d := universal_stage D s.over s.smooth (RegularCenter.universal s)
  have e : (i ≫ π).val.base ⁻¹' C = (i ≫ π).val.base ⁻¹' iterSing R n :=
    Set.ext fun x => center_on _ x.property
  rw [strict_off u i l,e,iterSing_on p.target (i ≫ π) k] at d
  obtain ⟨t,b⟩ := k.drop v (by omega) d
  apply NCOff.of_open s.over.source s.over.sourceReduced D.lift _ t b
  intro y hy
  exact D.above ⟨⟨ψ.val.base y,not_not.mp hy⟩,rfl⟩

theorem Label.pull_inside (a : Label R W Y n) (π : G ⟶ R) :
    ∀ y ∈ π.val.base ⁻¹' Y, y ∉ π.val.base ⁻¹' W → y ∈ interior (π.val.base ⁻¹' Y) := by
  intro y hy e
  apply mem_interior_iff_mem_nhds.mpr
  exact π.val.base.hom.continuous.continuousAt
    (mem_interior_iff_mem_nhds.mp (a.inside _ hy e))

theorem Label.lower (a : Label R W Y (n+1))
    (p : Over π (singularPart R (Y ∩ iterSing R n)))
    (s : Stage ψ (strict π (singularPart R (Y ∩ iterSing R n)) (Y ∩ iterSing R n))) :
    Label N ((ψ ≫ π).val.base ⁻¹' W) ((ψ ≫ π).val.base ⁻¹' Y) n := by
  let U : Opens R.space :=
    ⟨interior Y,isOpen_interior⟩ ⊓ boundedPart p.target p.targetReduced (n+2)
  have l : ∀ x ∈ U, x ∉ singularPart R (Y ∩ iterSing R n) := by
    rw [parts (a.center p.target)]
    rintro x ⟨v,g,b⟩ ⟨⟨_,t⟩,q⟩
    exact q (SmoothLocus.regularPart_iff.mpr (cut_smooth p.target p.targetReduced v g b t))
  have t := lower_on (n := n) p s (a.center p.target) l (fun _ hx => hx.2)
    (fun _ hx => ⟨fun e => e.2,fun e => ⟨interior_subset hx.1,e⟩⟩)
  apply Label.of_off s.over.source s.over.sourceReduced (analytic_preimage a.analytic _)
    (a.pull_inside _)
  apply t.enlarge
  intro x hx
  by_cases e : (ψ ≫ π).val.base x ∈ W
  · exact Or.inl e
  exact Or.inr fun q => hx ⟨a.inside _ q e,a.good _ q e⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups
