module

public import ANNS.ChapterIII.MarkedDropFlag

/-! # ANNS III.2.71–72. The intersection of any finite list of equations as a marked centre condition -/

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

variable {F G₀ : List (FiniteIdeal R)}

namespace FiniteIdeal

def cuts (A : FiniteIdeal R) (n : ℕ) : List (FiniteIdeal R) → FiniteIdeal R
  | [] => A
  | M :: F => (A.cuts n F).joint n M

theorem cuts_contains (A : FiniteIdeal R) (n : ℕ) (M : FiniteIdeal R)
    (v : M ∈ F) : M ^ n ≤ A.cuts n F := by
  induction F with
  | nil => exact (List.not_mem_nil v).elim
  | cons N F ih =>
    rw [cuts,joint]
    rcases List.mem_cons.mp v with rfl|u
    · exact le_sup_right
    exact le_sup_of_le_left (ih u)

theorem cuts_locus (g : IsComplexManifold R) (A : FiniteIdeal R) (hn : 0 < n)
    (F : List (FiniteIdeal R)) :
    locus (A.cuts n F).ideal n =
      locus A.ideal n ∩ {x | ∀ M ∈ F, x ∈ M.ideal.support} := by
  induction F with
  | nil => simp [cuts]
  | cons M F ih =>
    rw [cuts,joint_locus _ _ g hn,ih]
    ext x
    simp only [mem_inter_iff,mem_ofPred_eq,List.forall_mem_cons]
    tauto

theorem cuts_pull (A : FiniteIdeal R) (n : ℕ) (F : List (FiniteIdeal R)) (π : T ⟶ R) :
    (A.cuts n F).pull π = (A.pull π).cuts n (F.map (fun M => M.pull π)) := by
  induction F with
  | nil => rfl
  | cons M F ih => rw [cuts,List.map_cons,cuts,joint_pull,ih]

theorem cuts_maximum (g : IsComplexManifold R) (A : FiniteIdeal R) (hn : 0 < n)
    (v : SmoothFlag F) (e : F ≠ []) :
    MaximalOrder (A.cuts n F).ideal n := by
  cases F with
  | nil => exact (e rfl).elim
  | cons M F =>
    rw [cuts]
    exact joint_maximum _ g hn v.first

end FiniteIdeal

theorem SmoothFlag.cuts (p : ResolvesMarks d) (v : SmoothFlag F)
    (g : IsComplexManifold R) (hd : ∀ x, localDim R x ≤ ↑(d+F.length))
    (hc : IsCompact K) (hn : 0 < n) (e : F ≠ []) (A : FiniteIdeal R) :
    Drops (A.cuts n F) n K :=
  v.of_powers p g hd hc hn e (FiniteIdeal.cuts_contains A n)

theorem SmoothFlag.surface (v : SmoothFlag F)
    (g : IsComplexManifold R) (hd : ∀ x, localDim R x ≤ ↑(2+F.length))
    (hc : IsCompact K) (hn : 0 < n) (e : F ≠ []) (A : FiniteIdeal R) :
    Drops (A.cuts n F) n K := by
  apply SmoothFlag.cuts (d := 2) _ v g hd hc hn e
  rw [show ((2 : ℕ) : Dimension.Value) = 2 by simp]
  exact CleanMaximal.marks (δ := 2) clean_two

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
