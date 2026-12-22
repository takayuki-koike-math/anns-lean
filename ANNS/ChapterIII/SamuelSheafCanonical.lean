module

public import ANNS.ChapterIII.SamuelSheafLocal

/-! # ANNS III.2.71–72. Coherence and invariance under local comparisons -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1250000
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
variable {Γ : Comparisons R}

/-- The canonical ideal of minors with individual and total derivative bounds. -/
def minorSheaf (h : IsComplexManifold R) (A : FiniteIdeal R) (k n d : ℕ) : FiniteIdeal R :=
  FiniteIdeal.realize (minorSystem_local h A.locality k n d)

theorem minorSheaf_coherent (h : IsComplexManifold R) (A : FiniteIdeal R) (k n d : ℕ) :
    (minorSheaf h A k n d).ideal.IsCoherent :=
  (minorSheaf h A k n d).coherent (example_2_31_i h)

theorem minorSheaf_at (h : IsComplexManifold R) (A : FiniteIdeal R) (k n d : ℕ)
    (x : R.space) [IsNoetherianRing (LocalRing R x)] :
    (minorSheaf h A k n d).atPoint x =
      minorIdeal (constants R x) (A.atPoint x) k n d :=
  FiniteIdeal.realize_at _ x

theorem minorSheaf_pull (h : IsComplexManifold R) (A : FiniteIdeal R)
    (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (g : IsComplexManifold T) (k n d : ℕ) :
    (minorSheaf h A k n d).pull i = minorSheaf g (A.pull i) k n d := by
  apply FiniteIdeal.ext
  intro y
  let _ := ((corollary_2_5 h).2 (i.val.base y)).1
  let _ := ((corollary_2_5 g).2 y).1
  rw [FiniteIdeal.pull_at,minorSheaf_at,minorSheaf_at,FiniteIdeal.pull_at]
  exact congrFun (minorSystem_pull h A.atPoint i g k n d).symm y

theorem minorSheaf_kept (h : IsComplexManifold R) (b : Γ.Keeps A) (k n d : ℕ) :
    Γ.Keeps (minorSheaf h A k n d) := by
  intro S i j _ _ u
  let g := OpenRestriction.manifold i h
  rw [minorSheaf_pull h A i g,minorSheaf_pull h A j g,b u]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
