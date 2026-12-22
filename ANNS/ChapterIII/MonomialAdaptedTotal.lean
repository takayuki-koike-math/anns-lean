module

public import ANNS.ChapterIII.MonomialAdaptedDiscrete

/-! # ANNS III.2.71–72. The entire transformed boundary, including all exceptional components -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC} {n m : ℕ}
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
open PointBlowup ANNS.ChapterIII.ComplexTangent
open QuotientCoherence (germAt germAt_res)
open LocalCoordinates IsLocalRing
open scoped nonZeroDivisors
attribute [local instance] OpenLift.incl_open
variable {Ω : Opens (H m)} {Δ : Opens (H n)}
    {x : R.space} {y : T.space} {U V : Opens R.space}

open ANNS.ChapterIII.Coherence
variable {I : DefiningIdeal R}

open Atlas ChartModel
variable {Z : Set R.space} {r : ℕ}

open AnalyticGeometry.Codimension Crossings

open StrictBlowup
open Adapted OpenRestriction
open StrictBlowup.Product
attribute [local instance] Form.immersion IdentityGluing.Square.immersion
variable {π : T ⟶ R} {ρ : S ⟶ L}


open RegularCenter
variable {ι σ : Type} {D : ι → Set R.space} {C : Finset ι}

attribute [local instance] Axes.immersion

variable {R' : LocRingSpC} {p : Ω} {a : Form R Z x m (n+1)}

attribute [local instance] Panel.immersion
variable {W : Set R.space} {i : ι} {k : ℕ}

theorem empty_boundary (g : IsComplexManifold R) : Boundary (fun _ : Empty => (∅ : Set R.space)) := by
  let H := fun _ : Empty => (∅ : Set R.space)
  apply of_axes g
  intro x
  let a := g.chart.patches x
  have u (i : through H x) : False := i.val.elim
  let s : through H x ↪ Fin a.dim := ⟨fun i => (u i).elim,fun i => (u i).elim⟩
  exact axes_of_local (D := H) (fun _ => isClosed_empty) a.i a.center a.atCenter s
    (fun i => (u i).elim)

variable [Fintype ι]

theorem Boundary.disjoint_center (h : Boundary D) (b : Stage π Z)
    (w : Disjoint Z (selected D Finset.univ)) : CompatibleCenter D Z := by
  intro x hx
  obtain ⟨m,n,⟨a⟩⟩ := Adapted.form h.manifold b.smooth b.over.downstairs hx
  have u (i : through D x) : False :=
    disjoint_left.mp w hx ⟨i.val,Finset.mem_univ _,i.property⟩
  let s : through D x ↪ Fin (m+(n+1)) := ⟨fun i => (u i).elim,fun i => (u i).elim⟩
  exact ⟨m,n,⟨⟨a,s,fun i => (u i).elim⟩⟩⟩

theorem Boundary.selected_after (h : Boundary D) (π : T ⟶ R) (Z : Set R.space) :
    selected (after π D Z) Finset.univ = π.val.base ⁻¹' (selected D Finset.univ ∪ Z) := by
  ext y
  constructor
  · rintro ⟨_|i,_,t⟩
    · exact Or.inr t
    exact Or.inl ⟨i,Finset.mem_univ _,h.after_old t⟩
  intro hy
  by_cases v : π.val.base y ∈ Z
  · exact ⟨none,Finset.mem_univ _,v⟩
  obtain ⟨i,_,e⟩ := Or.resolve_right hy v
  exact ⟨some i,Finset.mem_univ _,(strict_off π (h.closed i) v).mpr e⟩

theorem Boundary.simple_after (h : Boundary D) (w : CompatibleCenter D Z) (d : Stage π Z) :
    Simple T (π.val.base ⁻¹' (selected D Finset.univ ∪ Z)) := by
  rw [← h.selected_after]
  exact (h.adapted w d).simple _

theorem Boundary.simple_discrete (h : Boundary D) (u : _root_.IsDiscrete Z) (d : Stage π Z) :
    Simple T (π.val.base ⁻¹' (selected D Finset.univ ∪ Z)) :=
  h.simple_after (h.discrete_center d.over.downstairs u) d

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial
