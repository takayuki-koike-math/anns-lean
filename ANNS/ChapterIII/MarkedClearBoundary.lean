module

public import ANNS.ChapterIII.MarkedRemoveComponents

/-! # ANNS III.2.71–72. Dimension descent allowing a vanishing ideal on entire components -/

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
variable {K : Set R.space}
variable {q : L ⟶ M.ideal.object} {P : FiniteIdeal L} {t : Route q k}
variable {W : Set M.ideal.object.space} {U₀ : Set L.space}

/-- The high order set can retain whole connected components over K. -/
def ClearsBoundary (A : FiniteIdeal R) (n : ℕ) (K : Set R.space) (k : ℕ) : Prop :=
  ∃ (T : LocRingSpC) (π : T ⟶ R) (r : Route π k) (D : FiniteIdeal T),
    r.Unrestricted ∧ r.Follow A n D ∧
    ∀ y ∈ locus D.ideal n \ interior (locus D.ideal n), π.val.base y ∉ K

theorem Clears.boundary (a : Clears A n K k) : ClearsBoundary A n K k := by
  obtain ⟨T,π,r,D,p,f,g⟩ := a
  exact ⟨T,π,r,D,p,f,fun y hy => g ⟨y,hy.1,rfl⟩⟩

theorem ClearsBoundary.start (h : IsComplexManifold R)
    (v : ∀ x ∈ locus A.ideal n \ interior (locus A.ideal n), x ∉ K) :
    ClearsBoundary A n K 0 := by
  obtain ⟨r,p,f⟩ := route_id h
  exact ⟨_,_,r,A,p,f _ _,v⟩

theorem ClearsBoundary.step (b : Stage π Z) (a : AlongCenter A.ideal Z n)
    (w : ClearsBoundary (A.up b a) n (π.val.base ⁻¹' K) d) : ClearsBoundary A n K (1+d) := by
  obtain ⟨S,ρ,s,G,v,g,w⟩ := w
  exact ⟨S,_,(Route.blow b).comp s,G,⟨True.intro,v⟩,(Route.blow_follow b a).comp g,w⟩

theorem CoefficientTransform.clear_more (c : CoefficientTransform A n M C)
    (g : ClearsBoundary (C.pull M.ideal.inclusionMap) (factorial (n+1))
      (M.ideal.inclusionMap.val.base ⁻¹' K) k) : Clears A (n+1) K (k+1) := by
  obtain ⟨L,q,t,P,p,f,v⟩ := g
  obtain ⟨T,π,r,D,N,E,u,h,d,m,w,j,y⟩ := c.lift_sequence p f
  apply Clears.prepend h d
  apply (c.tail m d w).clear_boundary u y
  intro z hz
  change ((u.hom ≫ N.ideal.inclusionMap) ≫ π).val.base z ∉ K
  rw [Category.assoc,j]
  exact v z hz

theorem Contact.clear_more (w : Contact h A n M)
    (g : ClearsBoundary ((A.coefficient h n).pull M.ideal.inclusionMap) (factorial (n+1))
      (M.ideal.inclusionMap.val.base ⁻¹' K) k) : Clears A (n+1) K (k+1) :=
  (CoefficientTransform.start w).clear_more g

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
