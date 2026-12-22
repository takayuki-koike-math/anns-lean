module

public import ANNS.ChapterIII.MarkedDropModification

/-! # ANNS III.2.71–72. Adjoining the powered equation of a smooth hypersurface forces maximal contact -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2450000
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

theorem FiniteIdeal.power_support (M : FiniteIdeal R) (g : IsComplexManifold R)
    (hn : 0 < n) : locus (M ^ n).ideal n = M.ideal.support := by
  simpa only [one_mul,locus_one] using (FiniteIdeal.locus_pow g M 1 hn)

theorem SimpleEquation.power_order (w : SimpleEquation M) (g : IsComplexManifold R)
    (hn : 0 < n) : MaximalOrder (M ^ n).ideal n := by
  intro x
  have v := FiniteIdeal.locus_pow_next g M 1 hn
  rw [one_mul] at v
  rw [v]
  exact w.order x

theorem SimpleEquation.contact_of_power (w : SimpleEquation M) (g : IsComplexManifold R)
    (e : M ^ (n+1) ≤ A) : Contact g A n M := by
  rw [Nat.add_comm n 1] at e
  have h : 0 < 1+n := by omega
  have v := (w.power_order g h).equation_contact g w (M.power_support g h).symm
  exact ⟨w,v.inside.trans (FiniteIdeal.derived_le g e n)⟩

namespace FiniteIdeal

def joint (A : FiniteIdeal R) (n : ℕ) (M : FiniteIdeal R) : FiniteIdeal R := A ⊔ M ^ n

theorem joint_contact (A : FiniteIdeal R) (n : ℕ)
    (g : IsComplexManifold R) (w : SimpleEquation M) : Contact g (A.joint (n+1) M) n M :=
  w.contact_of_power g le_sup_right

theorem joint_locus (A M : FiniteIdeal R) (g : IsComplexManifold R) (hn : 0 < n) :
    locus (A.joint n M).ideal n = locus A.ideal n ∩ M.ideal.support := by
  rw [joint,locus_sup,M.power_support g hn]

theorem joint_maximum (A : FiniteIdeal R) (g : IsComplexManifold R) (hn : 0 < n)
    (w : SimpleEquation M) : MaximalOrder (A.joint n M).ideal n :=
  fun x hx => w.power_order g hn x (loci (A := M ^ n) (B := A.joint n M) le_sup_right _ hx)

theorem joint_pull (A : FiniteIdeal R) (n : ℕ) (M : FiniteIdeal R) (π : T ⟶ R) :
    (A.joint n M).pull π = (A.pull π).joint n (M.pull π) := by
  rw [joint,pull_sup,pull_pow,joint]

end FiniteIdeal

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
