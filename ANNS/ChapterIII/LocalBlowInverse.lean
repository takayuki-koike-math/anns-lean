module

public import ANNS.ChapterIII.LocalBlowDouble
public import ANNS.ChapterIII.LocalCrossingPatch
public import ANNS.ChapterIII.CrossingInverse

/-! # ANNS III.2.71–72. Counting branches in holomorphic coordinates -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1480000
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
open Monomial Monomial.LocalCrossing Monomial.Depth
open ANNS.ChapterIII.ComplexTangent
open Atlas ChartModel LocalCoordinates
variable {c : T ⟶ S} {y : T.space}
variable {D : ι → Set R.space} {a : Finset ι}
variable {s : Finset (Fin n)} {f : H n → H n}

/-- Count the branches at the same time as producing the presentation. -/
theorem chart_bound [Fintype ι] (h : IsComplexSpace T) (r : Reduced T)
    (j : R ⟶ S) [LocallyRingedSpace.IsOpenImmersion j.val]
    (e : ClosedEmbedding.Presentation c) (b : Boundary D) (v : c.val.base y ∈ range j.val.base)
    (w : selected D a = j.val.base ⁻¹' range c.val.base) :
    LocalPresentation T y ∧ Depth.count T y ≤ a.card := by
  obtain ⟨t⟩ := reduced_square h r (Separation.complex b a) (red b a) e
    (defining D a).presentation j ((embed_range b a).trans w)
  let p : Piece (noMarks T) :=
    ⟨R,ι,inferInstance,D,b,a,vacant ι,fun z => z.elim,t.lift,t.immersion,fun z => z.elim⟩
  have g : y ∈ p.region := t.above v
  exact ⟨presented_of_piece p g,p.bound h g⟩

/-- The coordinate functions defining the branches can be part of any
local biholomorphic system. They need not include every coordinate. -/
theorem inverse_bound {i : T ⟶ (Atlas.plain n).object} {z : H n}
    (h : IsComplexSpace T) (r : Reduced T) (e : ClosedEmbedding.Presentation i)
    (v : i.val.base y = z) (hf : AnalyticAt ℂ f z)
    (d : Function.Bijective (fderiv ℂ f z))
    (w : ∀ᶠ t in 𝓝 z, t ∈ range i.val.base ↔ ∃ j ∈ s, f t j = 0) :
    LocalPresentation T y ∧ Depth.count T y ≤ s.card := by
  obtain ⟨g,U,V,hz,hv,hu,_,b⟩ := Biholomorphic.local_inverse hf d w (univ_mem (α := H n))
  let c : Chart (H n) := ⟨n,b.homeo⟩
  have k : (Atlas.plain n).Admits c := admits_of_inverse b.homeo
    (fun _ hx => plain_iff.mpr (b.forward _ hx))
    (fun _ hx => regular_plain.mpr (plain_iff.mpr (b.backward _ hx)))
  let p : target c := ⟨f z,hv⟩
  let j := morphism (param_regular k)
  let _ : LocallyRingedSpace.IsOpenImmersion j.val := param_open k
  apply chart_bound (a := s) h r j e (coordinate_boundary (target c))
    ⟨p,(b.left hz).trans v.symm⟩
  ext t
  let q : target c := t
  change (∃ l ∈ s, q.val l = 0) ↔ g q.val ∈ range i.val.base
  have a : g q.val ∈ range i.val.base ↔ ∃ l ∈ s, f (g q.val) l = 0 :=
    hu (b.invMap q.property)
  rw [b.right q.property] at a
  exact a.symm

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups
