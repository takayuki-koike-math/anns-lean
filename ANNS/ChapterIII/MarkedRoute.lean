module

public import ANNS.ChapterIII.MarkedContact

/-! # ANNS III.2.71–72. Fixed sequences of smooth blowups with optional open restrictions -/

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

/-- Keep the actual sequence of maps and centres, so that two ideals
may be compared on exactly the same sequence. Only blowups are counted. -/
inductive Route : {R T : LocRingSpC} → (T ⟶ R) → ℕ → Type 1
  | chart {R T : LocRingSpC} (i : T ⟶ R)
      [hi : LocallyRingedSpace.IsOpenImmersion i.val] : Route i 0
  | blow {R T : LocRingSpC} {π : T ⟶ R} {Z : Set R.space} (b : Stage π Z) : Route π 1
  | comp {R T S : LocRingSpC} {π : T ⟶ R} {ρ : S ⟶ T} {k l : ℕ}
      (r : Route π k) (s : Route ρ l) : Route (ρ ≫ π) (k+l)

namespace Route

variable {r : Route π k} {s : Route ρ d}

def Unrestricted : {R T : LocRingSpC} → {π : T ⟶ R} → {k : ℕ} → Route π k → Prop
  | _,_,_,_,@Route.chart _ _ i _ => Over i ∅
  | _,_,_,_,.blow _ => True
  | _,_,_,_,.comp u v => u.Unrestricted ∧ v.Unrestricted

def Follow : {R T : LocRingSpC} → {π : T ⟶ R} → {k : ℕ} → Route π k →
    FiniteIdeal R → ℕ → FiniteIdeal T → Prop
  | _,_,_,_,@Route.chart _ _ i _,A,_,B => B = A.pull i
  | _,_,_,_,.blow b,A,n,B => ∃ a : AlongCenter A.ideal _ n, B = A.up b a
  | _,_,_,_,.comp u v,A,n,B => ∃ C, u.Follow A n C ∧ v.Follow C n B

theorem chart_follow (A : FiniteIdeal R) (n : ℕ) (i : T ⟶ R)
    [LocallyRingedSpace.IsOpenImmersion i.val] : (chart i).Follow A n (A.pull i) := rfl

theorem blow_follow (b : Stage π Z) (a : AlongCenter A.ideal Z n) :
    (blow b).Follow A n (A.up b a) := ⟨a,rfl⟩

theorem Follow.comp (e : r.Follow A n D) (g : s.Follow D n G) :
    (r.comp s).Follow A n G := ⟨D,e,g⟩

theorem manifold (r : Route π k) (h : IsComplexManifold R) : IsComplexManifold T := by
  induction r with
  | chart i => exact OpenRestriction.manifold i h
  | blow t => exact RegularCenter.manifold h t
  | comp _ _ f g => exact g (f h)

theorem Follow.unique (e : r.Follow A n D) (g : r.Follow A n E) : D = E := by
  induction r with
  | chart i => exact Eq.trans e (Eq.symm g)
  | blow t =>
    obtain ⟨a,rfl⟩ := e
    obtain ⟨_,rfl⟩ := g
    rfl
  | comp _ _ f l =>
    obtain ⟨C,v,w⟩ := e
    obtain ⟨B,u,z⟩ := g
    obtain rfl := f v u
    exact l w z

end Route

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
