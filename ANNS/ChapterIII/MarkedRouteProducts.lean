module

public import ANNS.ChapterIII.MarkedMaximalContact

/-! # ANNS III.2.71–72. Products and weighted sums on one fixed sequence -/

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

namespace Route.Follow

theorem mul (f : r.Follow A n D) (g : r.Follow B m E) :
    r.Follow (A*B) (n+m) (D*E) := by
  induction r with
  | chart i =>
    change D * E = (A * B).pull i
    rw [FiniteIdeal.pull_mul,show D = A.pull i from f,show E = B.pull i from g]
  | blow t =>
    obtain ⟨a,rfl⟩ := f
    obtain ⟨v,rfl⟩ := g
    exact ⟨a.mul v,(FiniteIdeal.up_mul t a v).symm⟩
  | comp _ _ ih il =>
    obtain ⟨C,u,v⟩ := f
    obtain ⟨C',p,q⟩ := g
    exact (ih u p).comp (il v q)

theorem sup (f : r.Follow A n D) (g : r.Follow B n E) :
    r.Follow (A ⊔ B) n (D ⊔ E) := by
  induction r with
  | chart i =>
    change D ⊔ E = (A ⊔ B).pull i
    rw [FiniteIdeal.pull_sup,show D = A.pull i from f,show E = B.pull i from g]
  | blow t =>
    obtain ⟨a,rfl⟩ := f
    obtain ⟨v,rfl⟩ := g
    exact ⟨a.sup v,(FiniteIdeal.up_sup t a v).symm⟩
  | comp _ _ ih il =>
    obtain ⟨C,u,v⟩ := f
    obtain ⟨C',p,q⟩ := g
    exact (ih u p).comp (il v q)

theorem pow (f : r.Follow A n D) (m : ℕ) :
    r.Follow (A ^ m) (n*m) (D ^ m) := by
  induction r with
  | chart i =>
    change D ^ m = (A ^ m).pull i
    rw [FiniteIdeal.pull_pow,show D = A.pull i from f]
  | blow t =>
    obtain ⟨a,rfl⟩ := f
    exact ⟨a.pow m,(FiniteIdeal.up_pow t a m).symm⟩
  | comp _ _ ih il =>
    obtain ⟨C,u,v⟩ := f
    exact (ih u).comp (il v)

theorem mix (f : r.Follow A n D) (g : r.Follow B m E) :
    r.Follow (A.mix n B m) (n*m) (D.mix n E m) := by
  have u : r.Follow (B ^ n) (n*m) (E ^ n) := Nat.mul_comm m n ▸ g.pow n
  exact (f.pow m).sup u

end Route.Follow

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
