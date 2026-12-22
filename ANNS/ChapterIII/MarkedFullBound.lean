module

public import ANNS.ChapterIII.MarkedRouteWindow

/-! # ANNS III.2.71–72. Uniform stopping bounds when the whole order locus is taken at every step -/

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

variable {A B C M H₁ : FiniteIdeal R} {D E N F₁ : FiniteIdeal T} {G : FiniteIdeal S}
variable {h : IsComplexManifold R} {b : Stage π Z}
variable {r : Route π k} {s : Route ρ d}
variable {Y X : Set T.space}
open Nat (factorial factorial_succ factorial_pos)
variable {i : S ⟶ R} {j : L ⟶ T} {q : L ⟶ S} {W : Set S.space}
variable {K : Set R.space}
open OpenRestriction

/-- A bound for every choice of representatives of blowups at the entire
order locus. Existence of the smooth stages is checked separately. -/
def FullBound : {R : LocRingSpC} → FiniteIdeal R → ℕ → Set R.space → ℕ → Prop
  | _,A,n,K,0 => locus A.ideal n ⊆ Kᶜ
  | _,A,n,K,k+1 =>
    ∀ {T : LocRingSpC} {π : T ⟶ _} (b : Stage π (locus A.ideal n))
      (a : AlongCenter A.ideal (locus A.ideal n) n),
      FullBound (A.up b a) n (π.val.base ⁻¹' K) k

namespace FullBound

theorem zero_iff : FullBound A n K 0 ↔ locus A.ideal n ⊆ Kᶜ := by rw [FullBound]

theorem next (v : FullBound A n K (k+1)) (b : Stage π (locus A.ideal n))
    (a : AlongCenter A.ideal (locus A.ideal n) n) :
    FullBound (A.up b a) n (π.val.base ⁻¹' K) k := by
  rw [FullBound] at v
  exact v b a

theorem points : FullBound A n K k ↔ ∀ x ∈ K, FullBound A n {x} k := by
  induction k generalizing R with
  | zero =>
    simp only [zero_iff,subset_def,mem_compl_iff,mem_singleton_iff]
    grind
  | succ k ih =>
    rw [FullBound]
    constructor
    · intro u x hx
      rw [FullBound]
      intro T π b a
      apply ih.mpr
      intro y hy
      exact ih.mp (u b a) y (show π.val.base y ∈ K by rwa [show π.val.base y = x from hy])
    intro u T π b a
    apply ih.mpr
    intro y hy
    exact ih.mp (u _ hy b a) y rfl

theorem mono (v : FullBound A n K k) (s : Z ⊆ K) : FullBound A n Z k :=
  points.mpr fun x hx => points.mp v x (s hx)

theorem succ (g : IsComplexManifold R) (v : FullBound A n K k) : FullBound A n K (k+1) := by
  induction k generalizing R with
  | zero =>
    rw [FullBound]
    intro T π b a
    apply zero_iff.mpr
    intro y hy
    exact zero_iff.mp v (a.locus_up g A.finite b hy)
  | succ k ih =>
    rw [FullBound]
    intro T π b a
    exact ih (RegularCenter.manifold g b) (v.next b a)

theorem increase (g : IsComplexManifold R) (v : FullBound A n K k) (h : k ≤ d) :
    FullBound A n K d := by
  induction h with
  | refl => exact v
  | step _ ih => exact ih.succ g

end FullBound

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
