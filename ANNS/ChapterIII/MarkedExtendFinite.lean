module

public import ANNS.ChapterIII.MarkedExtendUnion

/-! # ANNS III.2.71–72. Local contact hypersurfaces may vary across the finitely many maximal points -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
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

variable {t : Route q k} {H : FiniteIdeal L}

variable {i' : T ⟶ R} {j' : L ⟶ R} {Q : Set R.space}

namespace Drops

theorem union_of_inter (g : IsComplexManifold R) (a : Drops A n K) (b : Drops A n Q)
    (hk : IsCompact K) (hq : IsCompact Q) (z : Disjoint (K ∩ Q) (locus A.ideal n)) :
    Drops A n (K ∪ Q) := by
  apply of_inter g
  rw [union_inter_distrib_right]
  have h := analytic_closed (analytic_locus g A.finite n)
  exact union g (hk.inter_right h) (hq.inter_right h)
    (disjoint_left.mpr fun _ hx hy => disjoint_left.mp z ⟨hx.1,hy.1⟩ hx.2)
    (a.mono inter_subset_left) (b.mono inter_subset_left)

theorem finite (g : IsComplexManifold R) (u : K.Finite)
    (h : ∀ x ∈ K, Drops A n {x}) : Drops A n K := by
  induction K, u using Set.Finite.induction_on with
  | empty => exact off g (by simp)
  | @insert x K e u ih =>
    rw [← singleton_union]
    exact union g isCompact_singleton u.isCompact (disjoint_singleton_left.mpr e)
      (h x (mem_insert _ _)) (ih fun y hy => h y (mem_insert_of_mem _ hy))

theorem finite_iff (g : IsComplexManifold R) (u : (K ∩ locus A.ideal n).Finite) :
    Drops A n K ↔ ∀ x ∈ K ∩ locus A.ideal n, Drops A n {x} :=
  ⟨fun a _ hx => a.mono (singleton_subset_iff.mpr hx.1),fun e => of_inter g (finite g u e)⟩

end Drops

theorem finite_drop (g : IsComplexManifold R) (w : ResolvesMarks d)
    (u : (K ∩ locus A.ideal (n+1)).Finite)
    (hd : ∀ x ∈ K ∩ locus A.ideal (n+1), localDim R x ≤ ↑(d+1))
    (e : K ⊆ (locus A.ideal (n+1+1))ᶜ) : Drops A (n+1) K :=
  (Drops.finite_iff g u).mpr fun x hx => point_drop g w (hd x hx) ⟨hx.2,e hx.1⟩

theorem finite_three (g : IsComplexManifold R) (u : (K ∩ locus A.ideal (n+1)).Finite)
    (hd : ∀ x ∈ K ∩ locus A.ideal (n+1), localDim R x ≤ 3)
    (e : K ⊆ (locus A.ideal (n+1+1))ᶜ) : Drops A (n+1) K :=
  (Drops.finite_iff g u).mpr fun x hx => point_three g (hd x hx) ⟨hx.2,e hx.1⟩

theorem lower_finite_three (g : IsComplexManifold R)
    (u : (K ∩ locus A.ideal (n+1)).Finite)
    (hd : ∀ x ∈ K ∩ locus A.ideal (n+1), localDim R x ≤ 3)
    (e : K ⊆ (locus A.ideal (n+1+1))ᶜ) :
    ∃ U : Opens R.space, K ⊆ U ∧
      ∃ (T : LocRingSpC) (π : T ⟶ R.restrict U) (k : ℕ) (r : Route π k) (D : FiniteIdeal T),
        r.Unrestricted ∧ r.Follow (A.pull (inclusion R U)) (n+1) D ∧
        Steps π ((inclusion R U).val.base ⁻¹' locus A.ideal (n+1)) k ∧
        Over π ((inclusion R U).val.base ⁻¹' locus A.ideal (n+1)) ∧
        IsComplexManifold T ∧ MaximalOrder D.ideal n :=
  (finite_three g u hd e).lower g e

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
