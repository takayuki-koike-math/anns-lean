module

public import ANNS.ChapterIII.MarkedDropPoint

/-! # ANNS III.2.71–72. An actual proper modification lowering the order on a neighbourhood -/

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

theorem Drops.on_window (a : Drops A n K) (v : K ⊆ V) :
    ∃ (U : Opens R.space) (k : ℕ), K ⊆ U ∧ U ≤ V ∧
      Clears (A.pull (inclusion R U)) n univ k := by
  obtain ⟨U,k,u,t⟩ := a
  refine ⟨U ⊓ V,k,fun _ h => ⟨u h,v h⟩,inf_le_right,
    t.smaller (inclusion R U) (inclusion R (U ⊓ V)) ?_⟩
  rw [OpenLift.incl_range,OpenLift.incl_range]
  exact fun _ h => h.1

theorem Clears.lower (g : IsComplexManifold R) (a : MaximalOrder A.ideal (n+1))
    (e : Clears A (n+1) univ k) :
    ∃ (T : LocRingSpC) (π : T ⟶ R) (r : Route π k) (D : FiniteIdeal T),
      r.Unrestricted ∧ r.Follow A (n+1) D ∧ Steps π (locus A.ideal (n+1)) k ∧
      Over π (locus A.ideal (n+1)) ∧ IsComplexManifold T ∧ MaximalOrder D.ideal n := by
  obtain ⟨T,π,r,p,D,f,v⟩ := Clears.global_iff.mp e
  exact ⟨T,π,r,D,p,f,f.steps g p,f.modification g p (Nat.succ_pos _) (a.dense g A.finite),
    r.manifold g,fun y => by rw [v]; exact notMem_empty y⟩

theorem Drops.lower (g : IsComplexManifold R) (a : Drops A (n+1) K)
    (e : K ⊆ (locus A.ideal (n+1+1))ᶜ) :
    ∃ U : Opens R.space, K ⊆ U ∧
      ∃ (T : LocRingSpC) (π : T ⟶ R.restrict U) (k : ℕ) (r : Route π k) (D : FiniteIdeal T),
        r.Unrestricted ∧ r.Follow (A.pull (inclusion R U)) (n+1) D ∧
        Steps π ((inclusion R U).val.base ⁻¹' locus A.ideal (n+1)) k ∧
        Over π ((inclusion R U).val.base ⁻¹' locus A.ideal (n+1)) ∧
        IsComplexManifold T ∧ MaximalOrder D.ideal n := by
  let V : Opens R.space := ⟨_,(analytic_closed (analytic_locus g A.finite (n+1+1))).isOpen_compl⟩
  obtain ⟨U,k,v,j,t⟩ := a.on_window (V := V) e
  have b : MaximalOrder (A.pull (inclusion R U)).ideal (n+1) :=
    (MaximalOrder.restrict_iff U).mpr j
  obtain ⟨T,π,r,D,p,f,s,m,h,u⟩ := t.lower (OpenRestriction.manifold (inclusion R U) g) b
  rw [A.locus_pull] at s m
  exact ⟨U,v,T,π,k,r,D,p,f,s,m,h,u⟩

theorem lower_three (g : IsComplexManifold R) (hd : localDim R x ≤ 3)
    (o : HasOrder (A.atPoint x) (n+1)) :
    ∃ U : Opens R.space, x ∈ U ∧
      ∃ (T : LocRingSpC) (π : T ⟶ R.restrict U) (k : ℕ) (r : Route π k) (D : FiniteIdeal T),
        r.Unrestricted ∧ r.Follow (A.pull (inclusion R U)) (n+1) D ∧
        Steps π ((inclusion R U).val.base ⁻¹' locus A.ideal (n+1)) k ∧
        Over π ((inclusion R U).val.base ⁻¹' locus A.ideal (n+1)) ∧
        IsComplexManifold T ∧ MaximalOrder D.ideal n := by
  obtain ⟨U,v,t⟩ := (point_three g hd o).lower g (singleton_subset_iff.mpr o.sharp)
  exact ⟨U,v (mem_singleton _),t⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
