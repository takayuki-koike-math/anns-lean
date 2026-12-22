module

public import ANNS.ChapterIII.SamuelTransportCompose

/-! # ANNS III.2.71–72. Local annihilation modulo an arbitrary finite ideal -/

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
variable {Γ : Comparisons R}

variable {e u : LocalRing R x} 
open Reduction

/-- Annihilation in the possibly nonreduced quotient by a finite ideal. -/
theorem quotient_annihilated (h : IsComplexManifold R) (A : FiniteIdeal R)
    (hx : x ∈ U) (hv : x ∈ V) (s : Sections R.space U) (g : Sections R.space V)
    (off : ∀ (y : R.space) (hy : y ∈ U) (t : y ∈ V),
      R.value ⟨y,t⟩ g ≠ 0 → germAt R hy s ∈ A.atPoint y) :
    ∃ n : ℕ, germAt R hv g ^ n * germAt R hx s ∈ A.atPoint x := by
  by_cases c : x ∈ A.ideal.support
  · let i := A.ideal.inclusionMap
    let z : A.ideal.base := ⟨x,c⟩
    let b := Pullback.read i (U := U) le_rfl s
    let d := Pullback.read i (U := V) le_rfl g
    have t : IsComplexSpace A.ideal.object := A.ideal.isComplexSpace h A.finite
    have o : ∀ (y : A.ideal.object.space) (hy : y ∈ pre i U) (v : y ∈ pre i V),
        A.ideal.object.value ⟨y,v⟩ d ≠ 0 → germAt _ hy b = 0 := by
      intro y hy v a
      dsimp only [b]
      rw [germ_read]
      refine (show RingHom.ker (Pullback.sharp i y) = A.atPoint (i.val.base y) from
        A.ideal.germRestrict_ker y).ge (off (i.val.base y) hy v ?_)
      intro p
      apply a
      change A.ideal.object.germValue y (germAt _ v d) = 0
      dsimp only [d]
      rw [germ_read,Cartier.Puncture.sharp_residue]
      exact p
    obtain ⟨n,m⟩ := StrictBlowup.annihilated t (show z ∈ pre i U from hx)
      (show z ∈ pre i V from hv) o
    refine ⟨n,?_⟩
    rw [← show RingHom.ker (Pullback.sharp i z) = A.atPoint x from A.ideal.germRestrict_ker z,
      RingHom.mem_ker,map_mul,map_pow]
    dsimp only [b,d] at m
    rw [germ_read,germ_read] at m
    exact m
  refine ⟨0,?_⟩
  change _ ∈ A.ideal.atPoint x
  rw [A.ideal.off_support c]
  trivial

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
