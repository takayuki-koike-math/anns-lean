module

public import ANNS.ChapterIII.MarkedLiftChangeContact
public import ANNS.ChapterIII.MarkedDropSlice

/-! # ANNS III.2.71–72. Two open maps between the restrictions to corresponding hypersurfaces. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000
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

open Monomial
variable {ℱ : ι → Set R.space} {ℰ : σ → Set T.space}

variable {U₀ : Set R.space} {ℋ : ι → Set R.space}

variable {Z₁ Z₂ W₁ W₂ Y₁ Y₂ : Set R.space} {p : ι}
variable {φ ψ χ : T ⟶ R} {Q Q' : Ideal (LocalRing T y)}
variable {f f' : S ⟶ T} {z : S.space} {H₂ C₁ : FiniteIdeal T}
    {B₁ : FiniteIdeal R} {V₂ : Set S.space}
attribute [local instance] EquationChange.lOpen EquationChange.rOpen

variable {c : EquationChange A C B M H₁ ℱ x}

theorem open_slice_of_eq (M : FiniteIdeal R) (i : S ⟶ R)
    [LocallyRingedSpace.IsOpenImmersion i.val] (a : G = M.pull i) :
    ∃ j : G.ideal.object ⟶ M.ideal.object, LocallyRingedSpace.IsOpenImmersion j.val ∧
      j ≫ M.ideal.inclusionMap = G.ideal.inclusionMap ≫ i := by
  subst G
  exact open_slice M.ideal i

/-- The two restrictions have a common source, including the nilpotent structure. -/
structure SliceChange (c : EquationChange A C B M H₁ ℱ x) where
  left : (M.pull c.left).ideal.object ⟶ M.ideal.object
  right : (M.pull c.left).ideal.object ⟶ H₁.ideal.object
  lOpen : LocallyRingedSpace.IsOpenImmersion left.val
  rOpen : LocallyRingedSpace.IsOpenImmersion right.val
  lComp : left ≫ M.ideal.inclusionMap = (M.pull c.left).ideal.inclusionMap ≫ c.left
  rComp : right ≫ H₁.ideal.inclusionMap = (M.pull c.left).ideal.inclusionMap ≫ c.right

theorem EquationChange.slice (c : EquationChange A C B M H₁ ℱ x) :
    Nonempty (SliceChange c) := by
  obtain ⟨l,hl,a⟩ := open_slice M.ideal c.left
  obtain ⟨r,hr,b⟩ := open_slice_of_eq H₁ c.right c.equation
  exact ⟨l,r,hl,hr,a,b⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
