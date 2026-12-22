module

public import ANNS.ChapterIII.MarkedDropAdjoin

/-! # ANNS III.2.71–72. Separating the order locus from a specified hypersurface by a common sequence -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2700000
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

theorem Route.Follow.joint (f : r.Follow A n D) (u : r.Follow M 1 N) :
    r.Follow (A.joint n M) n (D.joint n N) := by
  have t := u.pow n
  rw [one_mul] at t
  exact f.sup t

theorem Route.Follow.split_joint (f : r.Follow (A.joint n M) n D)
    (g : IsComplexManifold R) (hn : 0 < n) :
    ∃ B N, r.Follow A n B ∧ r.Follow M 1 N ∧ D = B.joint n N := by
  unfold FiniteIdeal.joint at f
  obtain ⟨B,X,u,v,rfl⟩ := f.split_sup
  have t : r.Follow (M ^ n) (1*n) X := by rwa [one_mul]
  obtain ⟨N,q,s⟩ := t.root g hn
  exact ⟨B,N,u,q,congrArg (B ⊔ ·) s⟩

theorem Clears.joint_iff (g : IsComplexManifold R) (hn : 0 < n) :
    Clears (A.joint n M) n K k ↔
      ∃ (T : LocRingSpC) (π : T ⟶ R) (r : Route π k) (D N : FiniteIdeal T),
        r.Unrestricted ∧ r.Follow A n D ∧ r.Follow M 1 N ∧
          π.val.base '' (locus D.ideal n ∩ N.ideal.support) ⊆ Kᶜ := by
  constructor
  · rintro ⟨T,π,r,E,u,f,a⟩
    obtain ⟨D,N,t,p,rfl⟩ := f.split_joint g hn
    rw [FiniteIdeal.joint_locus _ _ (r.manifold g) hn] at a
    exact ⟨T,π,r,D,N,u,t,p,a⟩
  rintro ⟨T,π,r,D,N,u,t,p,a⟩
  refine ⟨T,π,r,D.joint n N,u,t.joint p,?_⟩
  rwa [FiniteIdeal.joint_locus _ _ (r.manifold g) hn]

theorem SimpleEquation.separate_three (g : IsComplexManifold R) (w : SimpleEquation M)
    (hd : ∀ x, localDim R x ≤ 3) (hc : IsCompact K) (A : FiniteIdeal R)
    (hn : 0 < n) : Drops (A.joint n M) n K := by
  obtain ⟨n,rfl⟩ : ∃ d, n = d+1 := ⟨n-1,by omega⟩
  exact (CoefficientTransform.start (FiniteIdeal.joint_contact (M := M) A n g w)).three hd hc

theorem Drops.joint_separates (g : IsComplexManifold R) (w : SimpleEquation M)
    (hn : 0 < n) (a : Drops (A.joint n M) n K) :
    ∃ U : Opens R.space, K ⊆ U ∧
      ∃ (T : LocRingSpC) (π : T ⟶ R.restrict U) (k : ℕ) (r : Route π k)
        (D N : FiniteIdeal T), r.Unrestricted ∧ r.Follow (A.pull (inclusion R U)) n D ∧
          r.Follow (M.pull (inclusion R U)) 1 N ∧
          Steps π ((inclusion R U).val.base ⁻¹' (locus A.ideal n ∩ M.ideal.support)) k ∧
          Over π ((inclusion R U).val.base ⁻¹' (locus A.ideal n ∩ M.ideal.support)) ∧
          SimpleEquation N ∧ r.strictImage ((inclusion R U).val.base ⁻¹' M.ideal.support) =
            N.ideal.support ∧ Disjoint (locus D.ideal n) N.ideal.support := by
  obtain ⟨U,k,e,t⟩ := a
  let j := inclusion R U
  let h := OpenRestriction.manifold j g
  rw [FiniteIdeal.joint_pull] at t
  obtain ⟨T,π,r,D,N,p,f,q,b⟩ := (Clears.joint_iff h hn).mp t
  have c := f.joint q
  have s := c.steps h p
  have u := c.modification h p hn
    ((FiniteIdeal.joint_maximum (M := M.pull j) (A.pull j) h hn (w.pull j)).dense h ((A.pull j).joint n (M.pull j)).finite)
  rw [FiniteIdeal.joint_locus _ _ h hn,A.locus_pull,M.support_pull,← preimage_inter] at s u
  obtain ⟨v,y⟩ := q.simple h (w.pull j)
  rw [M.support_pull] at y
  refine ⟨U,e,T,π,k,r,D,N,p,f,q,s,u,v,y,disjoint_left.mpr ?_⟩
  exact fun z hz ht => b ⟨z,⟨hz,ht⟩,rfl⟩ (mem_univ _)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
