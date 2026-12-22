module

public import ANNS.ChapterIII.LocalBlowSmooth
public import ANNS.ChapterIII.SimpleCompactWindows

/-! # ANNS III.2.71–72. Simple normal crossings for the global morphism on a directed open cover -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1125000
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

/-- Even the global irreducible components are detected on sufficiently
large opens. Testing only one small chart per point would not suffice. -/
theorem Restricts.simple [Nonempty ι] (a : Restricts π P₀)
    (u : Compatible P₀) (c : Covers P₀) (g : IsComplexManifold G)
    (b : ∀ j, Simple (P₀ j).top ((P₀ j).map.val.base ⁻¹' W)) :
    Simple G (π.val.base ⁻¹' W) := by
  apply Stationary.simple_of_compact_windows g
  intro X hx
  obtain ⟨j,v⟩ := u.compact c (hx.image π.val.base.hom.continuous)
  obtain ⟨D⟩ := a j
  let U : Opens G.space := ⟨range D.lift.val.base,D.immersion.base_open.isOpen_range⟩
  have d : X ⊆ U := by
    intro x h
    exact D.full.ge (v ⟨x,h,rfl⟩)
  obtain ⟨i,hi,e⟩ := sub_open (inclusion G U) D.lift (OpenLift.incl_range G U).le
  have t := OpenRestriction.simple i (b j)
  change Simple _ ((i ≫ (P₀ j).map).val.base ⁻¹' W) at t
  rw [Chart.map,← D.comm,← Category.assoc,e] at t
  exact ⟨U,d,t⟩

variable {F : ι → Chart (singular R)}

theorem Compatible.desingularization [Nonempty ι] (a : Compatible F)
    (h : IsComplexSpace R) (hr : Reduced R) (c : Covers F)
    (b : ∀ j, Desingularization (F j).proj) :
    ∃ (G : LocRingSpC) (π : G ⟶ R), Desingularization π ∧ Restricts π F := by
  obtain ⟨G,π,t,d⟩ := a.smoothing h hr c fun j => (b j).toSmoothing
  refine ⟨G,π,⟨t,d.simple a c t.smooth ?_⟩,d⟩
  intro j
  change Simple _ ((F j).proj.val.base ⁻¹' ((F j).incl.val.base ⁻¹' singular R))
  rw [SingularLocus.preimage_open]
  exact (b j).normal

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups
