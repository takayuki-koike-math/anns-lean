module

public import ANNS.ChapterIII.MarkedFullCentres

/-! # ANNS III.2.71–72. Realizing a stopping bound by successive smooth full centres -/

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

variable {A B C M H₁ : FiniteIdeal R} {D E N F₁ : FiniteIdeal T} {G : FiniteIdeal S}
variable {h : IsComplexManifold R} {b : Stage π Z}
variable {r : Route π k} {s : Route ρ d}
variable {Y X : Set T.space}
open Nat (factorial factorial_succ factorial_pos)
variable {i : S ⟶ R} {j : L ⟶ T} {q : L ⟶ S} {W : Set S.space}
variable {K : Set R.space}
open OpenRestriction

def ClearsFull (A : FiniteIdeal R) (n : ℕ) (K : Set R.space) (k : ℕ) : Prop :=
  ∃ (T : LocRingSpC) (π : T ⟶ R) (r : Route π k) (D : FiniteIdeal T),
    r.Unrestricted ∧ r.FullCentres A n D ∧ π.val.base '' locus D.ideal n ⊆ Kᶜ

theorem ClearsFull.clears (u : ClearsFull A n K k) : Clears A n K k := by
  obtain ⟨T,π,r,D,p,f,g⟩ := u
  exact ⟨T,π,r,D,p,f.follow,g⟩

theorem ClearsFull.step (b : Stage π (locus A.ideal n))
    (a : AlongCenter A.ideal (locus A.ideal n) n)
    (w : ClearsFull (A.up b a) n (π.val.base ⁻¹' K) k) : ClearsFull A n K (k+1) := by
  obtain ⟨S,ρ,s,G,v,g,h⟩ := w
  rw [Nat.add_comm]
  refine ⟨S,_,(Route.blow b).comp s,G,⟨True.intro,v⟩,(Route.full_blow b a).comp g,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact h ⟨x,hx,rfl⟩

theorem FullBound.realize (g : IsComplexManifold R) (hd : Dense A.ideal.supportᶜ)
    (hn : 0 < n) (v : FullBound A n K k)
    (w : ∀ {T : LocRingSpC} {π : T ⟶ R} {d : ℕ} (r : Route π d) {D : FiniteIdeal T},
      r.Unrestricted → r.FullCentres A n D → Smooth T (locus D.ideal n)) :
    ClearsFull A n K k := by
  induction k generalizing R with
  | zero =>
    obtain ⟨r,p,f⟩ := Route.full_id g
    refine ⟨R,_,r,A,p,f _ _,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact zero_iff.mp v hx
  | succ k ih =>
    obtain ⟨r,p,f⟩ := Route.full_id g
    have H := w r p (f A n)
    have e := hd.mono (compl_subset_compl.mpr
      ((locus_anti A.ideal hn).trans (locus_one _).le))
    obtain ⟨T,π,b,_⟩ := RegularCenter.step g H e
    have a := (centre_iff g A.finite H).mpr (Subset.refl _)
    apply ClearsFull.step b a
    refine ih (RegularCenter.manifold g b) (a.dense A.finite b hd) (v.next b a) ?_
    intro S ρ d s G u y
    exact w ((Route.blow b).comp s) ⟨True.intro,u⟩ ((Route.full_blow b a).comp y)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
