module

public import ANNS.ChapterIII.MarkedLiftChangeSequence

/-! # ANNS III.2.71–72. Simultaneous lifted comparison of two initial maximal contacts at every point of the final cosupport. -/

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

/-- The comparison exists after the whole sequence, with the two transformed
coefficient data on one and the same ambient space. -/
theorem Contact.change_after [Finite ι] (v : Contact h A n M) (w : Contact h A n H₁)
    (b : Boundary (augmented M.ideal.support ℱ))
    (b' : Boundary (augmented H₁.ideal.support ℱ))
    (u : r.Follow A (n+1) D) (hy : y ∈ locus D.ideal (n+1)) :
    ∃ P F E N N' : FiniteIdeal T,
      r.Follow (A.homogenize h n) (n+1) P ∧
      r.Follow ((A.homogenize h n).coefficient h n) (factorial (n+1)) F ∧
      r.Follow (A.derived h n) 1 E ∧ r.Follow M 1 N ∧ r.Follow H₁ 1 N' ∧
      Equivalent D (n+1) P (n+1) ∧
      CoefficientTransform P n N F ∧ CoefficientTransform P n N' F ∧
      ∃ (c : EquationChange (A.homogenize h n) ((A.homogenize h n).coefficient h n)
          (A.derived h n) M H₁ ℱ (π.val.base y))
        (c' : EquationChange P F E N N' (r.family ℱ) y) (q : c'.space ⟶ c.space),
        c'.left ≫ π = q ≫ c.left ∧ c'.right ≫ π = q ≫ c.right := by
  obtain ⟨c⟩ := v.change w b b' (u.loci h hy)
  obtain ⟨P,a,_,eq⟩ := Equivalent.compare (Equivalent.symm (A.homogenize_equiv h n)) u
  obtain ⟨F,f,_,_⟩ := FiniteIdeal.coefficient_follow h a
  rw [Nat.add_comm n 1] at u
  obtain ⟨E,g,le⟩ := u.giraud h
  obtain ⟨N,p,_⟩ := u.contact v
  obtain ⟨N',p',_⟩ := u.contact w
  have t : y ∈ E.ideal.support := by
    have s := FiniteIdeal.loci le 1
    rw [locus_one,locus_one,FiniteIdeal.derived_support] at s
    exact s hy
  exact ⟨P,F,E,N,N',a,f,g,p,p',eq,v.homogenized.tail p a f,w.homogenized.tail p' a f,
    c,c.sequence h a f g p p' t⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
