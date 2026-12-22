module

public import ANNS.ChapterIII.MarkedThresholdRestriction

/-! # ANNS III.2.71–72. Bounding the residual order only over the current order locus -/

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
open SurfaceDescent
variable {K : Set R.space} {P : FiniteIdeal S}

namespace FiniteIdeal

theorem locus_pow_next (h : IsComplexManifold R) (A : FiniteIdeal R)
    (n : ℕ) (hd : 0 < d) :
    locus (A ^ d).ideal (n*d+1) = locus A.ideal (n+1) := by
  ext x
  constructor
  · intro hx
    have t := locus_anti (A ^ d).ideal (Nat.le_succ (n*d)) hx
    rw [locus_pow h A n hd] at t
    by_contra v
    have e : HasOrder (A.atPoint x) n := ⟨t,v⟩
    apply (order_pow h e d).sharp
    rw [← pow_at]
    exact hx
  intro hx
  have w := (locus_pow h A (n+1) hd).ge hx
  apply locus_anti (A ^ d).ideal _ w
  rw [Nat.add_mul,one_mul]
  omega

theorem locus_mix_next (h : IsComplexManifold R) (hn : 0 < n) (hm : 0 < m) :
    locus (A.mix n B m).ideal (n*m+1) =
      locus A.ideal (n+1) ∩ locus B.ideal (m+1) := by
  rw [mix,locus_sup,locus_pow_next h A n hm,Nat.mul_comm n m,locus_pow_next h B m hn]

end FiniteIdeal

/-- The residual factor B need only have order at most m at points where
the marked ideal A still has order at least n. -/
def ResidualBound (A : FiniteIdeal R) (n : ℕ) (B : FiniteIdeal R) (m : ℕ) : Prop :=
  ∀ x ∈ locus A.ideal n, x ∉ locus B.ideal (m+1)

namespace ResidualBound

theorem start (w : MaximalOrder B.ideal m) (A : FiniteIdeal R) (n : ℕ) :
    ResidualBound A n B m := fun x _ => w x

theorem pull (v : ResidualBound A n B m) (i : T ⟶ R)
    [LocallyRingedSpace.IsOpenImmersion i.val] :
    ResidualBound (A.pull i) n (B.pull i) m := by
  unfold ResidualBound
  rw [A.locus_pull,B.locus_pull]
  exact fun _ hx => v _ hx

theorem maximal (v : ResidualBound A n B m) (h : IsComplexManifold R)
    (hn : 0 < n) (hm : 0 < m) : MaximalOrder (A.mix n B m).ideal (n*m) := by
  intro x
  rw [FiniteIdeal.locus_mix_next h hn hm]
  exact fun hx => v _ (locus_anti _ (Nat.le_succ _) hx.1) hx.2

theorem exact (v : ResidualBound A n B m) (hx : x ∈ locus A.ideal n)
    (u : x ∈ locus B.ideal m) : HasOrder (B.atPoint x) m := ⟨u,v x hx⟩

theorem zero (v : ResidualBound A n B 0) (hx : x ∈ locus A.ideal n) : B.atPoint x = ⊤ := by
  have e := v x hx
  rw [locus_one,DefiningIdeal.mem_support,not_ne_iff] at e
  exact e

end ResidualBound

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
