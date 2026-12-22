module

public import ANNS.ChapterIII.MarkedSliceChangeFixed

/-! # ANNS III.2.71–72. Simultaneous factorization through both slice maps. -/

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
attribute [local instance] SliceChange.lOpen SliceChange.rOpen
variable {u : M.ideal.object.space} {v : H₁.ideal.object.space}

/-- Simultaneous factorization through the restrictions. It only requires an
ambient comparison and a map into the first hypersurface over the left arrow. -/
theorem SliceChange.factor (s : SliceChange c)
    (p : S ⟶ c.space) (a : S ⟶ M.ideal.object) (d : S ⟶ H₁.ideal.object)
    (e : a ≫ M.ideal.inclusionMap = p ≫ c.left)
    (f : d ≫ H₁.ideal.inclusionMap = p ≫ c.right) :
    ∃ t : S ⟶ (M.pull c.left).ideal.object,
      t ≫ (M.pull c.left).ideal.inclusionMap = p ∧
      t ≫ s.left = a ∧ t ≫ s.right = d := by
  have hp : (M.pull c.left).ideal.Vanishes p := by
    apply (extend_matches M.ideal c.left p).mpr
    rw [← e]
    exact (M.ideal.kills_iff _).mp (ClosedEmbedding.kills_comp _)
  let t := (M.pull c.left).ideal.lift p hp
  have ht : t ≫ (M.pull c.left).ideal.inclusionMap = p :=
    (M.pull c.left).ideal.lift_comp _ _
  refine ⟨t,ht,?_,?_⟩
  · apply (cancel_mono M.ideal.inclusionMap).mp
    rw [Category.assoc,s.lComp,← Category.assoc,ht,e]
  · apply (cancel_mono H₁.ideal.inclusionMap).mp
    rw [Category.assoc,s.rComp,← Category.assoc,ht,f]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
