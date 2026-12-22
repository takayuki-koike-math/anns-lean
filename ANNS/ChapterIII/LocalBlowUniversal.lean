module

public import ANNS.ChapterIII.LocalBlowTails

/-! # ANNS III.2.71–72. The universal property of the limit on reduced spaces mapping generically off the support -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1190000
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
attribute [local instance] Chart.opened
variable {C D E : Chart W} {P₀ : ι → Chart W}
variable {τ : N ⟶ R} {p q : T ⟶ G} {s : Stabilizing W}

namespace Stabilizing
variable (s : Stabilizing W)

/-- On reduced test spaces meeting the ordinary part densely, a map
lifts to the limit if it lifts to every finite level. No compatibility
or choices of transition morphisms have to be supplied. -/
theorem lift_iff (b : Over π W) (a : Restricts π s.chart)
    (h : IsComplexSpace T) (r : Reduced T) (d : Dense (i.val.base ⁻¹' Wᶜ)) :
    (∃! f : T ⟶ G, f ≫ π = i) ↔ ∀ n, ∃ f : T ⟶ s.space n, f ≫ s.map n = i := by
  constructor
  · rintro ⟨f,v,_⟩ n
    exact ⟨f ≫ s.tail b a n,by rw [Category.assoc,s.factor,v]⟩
  intro l
  apply lift_local b h r d
  intro x
  obtain ⟨n,c⟩ := s.cover (i.val.base x)
  obtain ⟨f,fe⟩ := l n
  let j := inclusion T (preOpen i (s.chart n).region)
  obtain ⟨v,e⟩ := (s.square n).factor (j ≫ f) (by
    rw [Category.assoc,fe]
    rintro _ ⟨y,rfl⟩
    exact y.property)
  obtain ⟨D⟩ := a n
  refine ⟨_,j,v ≫ D.lift,inferInstance,⟨⟨x,c⟩,rfl⟩,?_⟩
  rw [Category.assoc,D.comm,← (s.square n).comm,← Category.assoc,e,
    Category.assoc,fe]

theorem universal (b : Over π W) (a : Restricts π s.chart)
    (h : IsComplexSpace T) (r : Reduced T) (d : Dense (i.val.base ⁻¹' Wᶜ))
    (f : ∀ n, T ⟶ s.space n) (e : ∀ n, f n ≫ s.map n = i) :
    ∃! v : T ⟶ G, v ≫ π = i ∧ ∀ n, v ≫ s.tail b a n = f n := by
  obtain ⟨v,g,u⟩ := (s.lift_iff b a h r d).mpr (fun n => ⟨f n,e n⟩)
  refine ⟨v,⟨g,?_⟩,fun _ t => u _ t.1⟩
  intro n
  exact unique_over (s.initial n).modification h r d
    (by rw [Category.assoc,s.factor,g]) (e n)

theorem unique_limit (b : Over π W) (a : Restricts π s.chart)
    (c : Over τ W) (l : Restricts τ s.chart) :
    ∃ e : G ≅ N, e.hom ≫ τ = π ∧ e.inv ≫ π = τ := by
  obtain ⟨f,u,_⟩ := (s.lift_iff c l b.source b.sourceReduced b.dense).mpr
    (fun n => ⟨_,s.factor b a n⟩)
  obtain ⟨g,v,_⟩ := (s.lift_iff b a c.source c.sourceReduced c.dense).mpr
    (fun n => ⟨_,s.factor c l n⟩)
  refine ⟨⟨f,g,?_,?_⟩,u,v⟩
  · exact unique_over b b.source b.sourceReduced b.dense
      (by rw [Category.assoc,v,u]) (Category.id_comp _)
  exact unique_over c c.source c.sourceReduced c.dense
    (by rw [Category.assoc,u,v]) (Category.id_comp _)

end Stabilizing

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups
