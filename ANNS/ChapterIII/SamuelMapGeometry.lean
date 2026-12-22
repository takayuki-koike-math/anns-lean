module

public import ANNS.ChapterIII.SamuelMapRank

/-! # ANNS III.2.71–72. Stalk profiles on manifolds and open pullback -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2280000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel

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
open SurfaceDescent
variable {K : Set R.space} {P : FiniteIdeal S}
variable {i : S ⟶ R} {j : L ⟶ T} {q : L ⟶ S} {W : Set S.space}
open OpenRestriction
variable {W₀ Z₀ : Set R.space} {A' : FiniteIdeal R}
attribute [local instance] Patch.immersion
open Dimension
variable {δ : Dimension.Value}
variable {g : IsComplexManifold R} {l : ℕ}
open PointPrincipal
open Components

variable {V₁ : Opens M.ideal.object.space}

variable {K₀ : Set R.space} {d₀ : ℕ}

variable {F G₀ : List (FiniteIdeal R)}

variable {t : Route q k}

open ComplexTangent
variable {H₀ : ℕ → ℕ} {p : Ω}

def ranks (A : FiniteIdeal R) (x : R.space) := profile (constants R x) (A.atPoint x)

def modelAxes (p : Ω) : Samuel.Axes (constants (model Ω) p) (Fin m) :=
  ⟨modelFrame p,complex_residue _ _⟩

theorem axes_at (a : ModeledAt R x n) :
    Nonempty (Samuel.Axes (constants R x) (Fin n)) := by
  obtain ⟨u,rfl⟩ := a.patch
  refine (congrArg (fun z => Nonempty (Samuel.Axes (constants R z) (Fin u.dim))) u.atCenter).mp ?_
  exact ⟨(modelAxes u.center).pull (openStalk u.i u.center) (compatible u.i u.center)⟩

theorem real_at (h : IsComplexManifold R) (a : ModeledAt R x n) (A : FiniteIdeal R) :
    Realized (Fin n) (ranks A x) := by
  let _ := ((corollary_2_5 h).2 x).1
  obtain ⟨w⟩ := axes_at a
  exact w.realized MonomialOrder.lex _

theorem ranks_pull (A : FiniteIdeal R) (h : IsComplexManifold R)
    (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val] (y : T.space) :
    ranks (A.pull i) y = ranks A (i.val.base y) := by
  have g := OpenRestriction.manifold i h
  let _ := ((corollary_2_5 g).2 y).1
  let _ := ((corollary_2_5 h).2 (i.val.base y)).1
  obtain ⟨d,⟨w⟩⟩ := maximal_frame g y
  let w₁ : Samuel.Axes (constants T y) (Fin d) := ⟨w,complex_residue _ _⟩
  exact profile_congr (e := openStalk i y) w₁ (compatible i y) _ (A.pull_at i y).symm

theorem order_at (h : IsComplexManifold R) (A : FiniteIdeal R) (x : R.space) (k : ℕ) :
    ranks A x k = 0 ↔ x ∈ locus A.ideal (k+1) := by
  let _ := ((corollary_2_5 h).2 x).1
  obtain ⟨d,⟨w⟩⟩ := maximal_frame h x
  let w₁ : Samuel.Axes (constants R x) (Fin d) := ⟨w,complex_residue _ _⟩
  exact w₁.order_iff _ _

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
