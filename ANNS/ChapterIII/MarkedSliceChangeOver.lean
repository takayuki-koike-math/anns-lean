module

public import ANNS.ChapterIII.MarkedSliceChangeFactor

/-! # ANNS III.2.71–72. Both comparisons commute with arbitrary ambient maps carrying the hypersurfaces. -/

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

theorem SliceChange.over {c' : EquationChange D F₁ E N H₂ ℰ y}
    (s : SliceChange c) (s' : SliceChange c') (q : c'.space ⟶ c.space)
    (l : c'.left ≫ π = q ≫ c.left) (w : c'.right ≫ π = q ≫ c.right)
    (a : N.ideal.object ⟶ M.ideal.object) (d : H₂.ideal.object ⟶ H₁.ideal.object)
    (e : a ≫ M.ideal.inclusionMap = N.ideal.inclusionMap ≫ π)
    (f : d ≫ H₁.ideal.inclusionMap = H₂.ideal.inclusionMap ≫ π) :
    ∃ t : (N.pull c'.left).ideal.object ⟶ (M.pull c.left).ideal.object,
      t ≫ (M.pull c.left).ideal.inclusionMap = (N.pull c'.left).ideal.inclusionMap ≫ q ∧
      t ≫ s.left = s'.left ≫ a ∧ t ≫ s.right = s'.right ≫ d := by
  apply s.factor
  · rw [Category.assoc,e,← Category.assoc,s'.lComp,Category.assoc,l,Category.assoc]
  · rw [Category.assoc,f,← Category.assoc,s'.rComp,Category.assoc,w,Category.assoc]

theorem Route.Follow.support_last (h : IsComplexManifold R) (u : r.Follow A (n+1) D)
    (p : r.Follow (A.derived h n) 1 E) : locus D.ideal (n+1) ⊆ E.ideal.support := by
  rw [Nat.add_comm n 1] at u
  obtain ⟨G,g,v⟩ := u.giraud h
  have z := FiniteIdeal.loci v 1
  rw [locus_one,locus_one,FiniteIdeal.derived_support] at z
  rw [p.unique g]
  exact z

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
