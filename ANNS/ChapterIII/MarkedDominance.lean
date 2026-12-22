module

public import ANNS.ChapterIII.MarkedWeightedSequences

/-! # ANNS III.2.71–72. Inclusion of all admissible sequences and order loci -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2250000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked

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
open RegularCenter
open Along
attribute [local instance] IdentityGluing.Square.immersion
variable {π : T ⟶ R} {ρ : S ⟶ T}
variable {J F : DefiningIdeal R} {d k : ℕ} {ι σ : Type}

open SurfaceDescent.Curve
open scoped ENat
variable {p : Ω}

variable {A B C H₁ : FiniteIdeal R} {D E F₁ : FiniteIdeal T} {G : FiniteIdeal S}
variable {h : IsComplexManifold R} {b : Stage π Z}
variable {r : Route π k} {s : Route ρ d}
variable {Y X : Set T.space}

def Dominates (A : FiniteIdeal R) (n : ℕ) (B : FiniteIdeal R) (m : ℕ) : Prop :=
  ∀ {T : LocRingSpC} {π : T ⟶ R} {k : ℕ} {D : FiniteIdeal T} {r : Route π k},
    r.Follow A n D → ∃ E, r.Follow B m E ∧ locus D.ideal n ⊆ locus E.ideal m

theorem Equivalent.dominates (e : Equivalent A n B m) : Dominates A n B m := by
  intro T π k D r f
  obtain ⟨E,g,v,_⟩ := e.compare f
  exact ⟨E,g,v.ge⟩

namespace Dominates

theorem refl (A : FiniteIdeal R) (n : ℕ) : Dominates A n A n :=
  Equivalent.dominates (Equivalent.refl A n)

theorem trans (e : Dominates A n B m) (g : Dominates B m C d) : Dominates A n C d := by
  intro T π k D r f
  obtain ⟨E,u,v⟩ := e f
  obtain ⟨F,p,q⟩ := g u
  exact ⟨F,p,v.trans q⟩

theorem antisymm (e : Dominates A n B m) (g : Dominates B m A n) : Equivalent A n B m := by
  intro T π k r Y
  constructor
  · rintro ⟨D,f,rfl⟩
    obtain ⟨E,u,v⟩ := e f
    obtain ⟨F,p,q⟩ := g u
    rw [p.unique f] at q
    exact ⟨E,u,q.antisymm v⟩
  rintro ⟨E,f,rfl⟩
  obtain ⟨D,u,v⟩ := g f
  obtain ⟨F,p,q⟩ := e u
  rw [p.unique f] at q
  exact ⟨D,u,q.antisymm v⟩

theorem tail (e : Dominates A n B m) (f : r.Follow A n D) (g : r.Follow B m E) :
    Dominates D n E m := by
  intro S ρ d G s u
  obtain ⟨H,⟨C,p,q⟩,w⟩ := e (f.comp u)
  obtain rfl := g.unique p
  exact ⟨H,q,w⟩

theorem derivative (h : IsComplexManifold R) (hn : 0 < n) (e : B ≤ A.derived h d) :
    Dominates A (n+d) B n := by
  intro T π k D r f
  obtain ⟨E,g,u⟩ := f.inherited e
  refine ⟨E,g,?_⟩
  rw [← D.derived_locus (r.manifold h) hn d]
  exact FiniteIdeal.loci u _

theorem inclusion (h : IsComplexManifold R) (hn : 0 < n) (e : B ≤ A) :
    Dominates A n B n :=
  derivative (A := A) (d := 0) h hn (by rwa [FiniteIdeal.derived_zero])

theorem mix (h : IsComplexManifold R) (hn : 0 < n) (hm : 0 < m)
    (e : Dominates A n B m) : Equivalent (A.mix n B m) (n*m) A n := by
  intro T π k r Y
  rw [Route.ends_mix h hn hm]
  constructor
  · rintro ⟨_,_,⟨D,f,rfl⟩,⟨E,g,rfl⟩,rfl⟩
    obtain ⟨G,u,v⟩ := e f
    rw [u.unique g] at v
    rw [inter_eq_left.mpr v]
    exact f.ends
  rintro ⟨D,f,rfl⟩
  obtain ⟨E,g,u⟩ := e f
  exact ⟨_,_,f.ends,g.ends,(inter_eq_left.mpr u).symm⟩

end Dominates

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
