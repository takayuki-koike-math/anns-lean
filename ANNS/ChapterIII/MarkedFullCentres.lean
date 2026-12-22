module

public import ANNS.ChapterIII.MarkedBoundCompact

/-! # ANNS III.2.71–72. Sequences whose centres are exactly the successive order loci -/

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

namespace Route

def FullCentres : {R T : LocRingSpC} → {π : T ⟶ R} → {k : ℕ} → Route π k →
    FiniteIdeal R → ℕ → FiniteIdeal T → Prop
  | _,_,_,_,@Route.chart _ _ i _,A,_,B => B = A.pull i
  | _,_,_,_,@Route.blow _ _ _ Z b,A,n,B =>
    Z = locus A.ideal n ∧ ∃ a : AlongCenter A.ideal Z n, B = A.up b a
  | _,_,_,_,.comp u v,A,n,B => ∃ C, u.FullCentres A n C ∧ v.FullCentres C n B

theorem FullCentres.follow (u : r.FullCentres A n D) : r.Follow A n D := by
  induction r with
  | chart i => exact u
  | blow b => exact u.2
  | comp _ _ ih il =>
    obtain ⟨B,v,w⟩ := u
    exact (ih v).comp (il w)

theorem FullCentres.comp (u : r.FullCentres A n D) (v : s.FullCentres D n G) :
    (r.comp s).FullCentres A n G := ⟨D,u,v⟩

theorem full_blow (b : Stage π (locus A.ideal n)) (a : AlongCenter A.ideal (locus A.ideal n) n) :
    (Route.blow b).FullCentres A n (A.up b a) := ⟨rfl,a,rfl⟩

theorem dimension (r : Route π k) (g : IsComplexManifold R) (y : T.space) :
    ModeledAt T y d ↔ ModeledAt R (π.val.base y) d := by
  induction r with
  | chart i => exact (ModeledAt.open_iff i).symm
  | blow b => exact RegularCenter.dimension g b y
  | comp r s ih il => exact (il (r.manifold g) y).trans (ih g _)

theorem localDim (r : Route π k) (g : IsComplexManifold R) (y : T.space) :
    Dimension.localDim T y = Dimension.localDim R (π.val.base y) := by
  obtain ⟨d,h⟩ := (r.manifold g).chart y
  exact (Dimension.smooth h).trans (Dimension.smooth ((r.dimension g y).mp h)).symm

theorem full_id (h : IsComplexManifold R) :
    ∃ r : Route (𝟙 R) 0, r.Unrestricted ∧ ∀ A : FiniteIdeal R, ∀ n, r.FullCentres A n A := by
  let _ : LocallyRingedSpace.IsOpenImmersion (𝟙 R : R ⟶ R).val := iso_open (Iso.refl R)
  exact ⟨.chart (𝟙 R),iso_over (example_2_31_i h) (example_2_31_i h)
    (Components.manifold_reduced h) (Components.manifold_reduced h) (Iso.refl R),
    fun A _ => A.pull_id.symm⟩

end Route

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
