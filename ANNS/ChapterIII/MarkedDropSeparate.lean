module

public import ANNS.ChapterIII.MarkedDropStrict

/-! # ANNS III.2.71–72. Moving the strict intersection of smooth hypersurfaces off the order locus -/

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

def Separates (A : FiniteIdeal R) (n : ℕ) (F : List (FiniteIdeal R)) (K : Set R.space) : Prop :=
  ∃ U : Opens R.space, K ⊆ U ∧
    ∃ (T : LocRingSpC) (π : T ⟶ R.restrict U) (k : ℕ) (r : Route π k)
      (D : FiniteIdeal T),
      let i := inclusion R U
      let W := i.val.base ⁻¹' (locus A.ideal n ∩ {x | ∀ M ∈ F, x ∈ M.ideal.support})
      r.Unrestricted ∧ r.Follow (A.pull i) n D ∧ IsComplexManifold T ∧ Steps π W k ∧
        Over π W ∧ (∀ M ∈ F, ∃ N, r.Follow (M.pull i) 1 N ∧ SimpleEquation N ∧
          r.strictImage (i.val.base ⁻¹' M.ideal.support) = N.ideal.support) ∧
        Disjoint (locus D.ideal n) {y | ∀ M ∈ F, y ∈ r.strictImage (i.val.base ⁻¹' M.ideal.support)}

theorem Drops.separates (g : IsComplexManifold R) (hn : 0 < n)
    (v : SmoothFlag F) (e : F ≠ []) (w : ∀ M ∈ F, SimpleEquation M)
    (t : Drops (A.cuts n F) n K) : Separates A n F K := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
  have b := FiniteIdeal.cuts_maximum g A hn v e
  obtain ⟨U,hU,T,π,k,r,D,p,f,s,u,h,o⟩ := t.lower g (fun x _ => b x)
  rw [FiniteIdeal.cuts_locus g A hn] at s u
  obtain ⟨B,q,c,a⟩ := f.cuts_on_open g hn _ w
  refine ⟨U,hU,T,π,k,r,B,p,q,h,s,u,c,disjoint_left.mpr ?_⟩
  exact fun y hy hy' => o y (a.ge ⟨hy,hy'⟩)

theorem SmoothFlag.separates (v : SmoothFlag F)
    (g : IsComplexManifold R) (hd : ∀ x, localDim R x ≤ ↑(2+F.length))
    (hc : IsCompact K) (hn : 0 < n) (e : F ≠ []) (w : ∀ M ∈ F, SimpleEquation M)
    (A : FiniteIdeal R) : Separates A n F K :=
  (v.surface g hd hc hn e A).separates g hn v e w

theorem separate_pair_four (g : IsComplexManifold R) (a : SimpleEquation M)
    (b : SimpleEquation B) (c : SimpleEquation (B.pull M.ideal.inclusionMap))
    (hd : ∀ x, localDim R x ≤ 4) (hc : IsCompact K) (A : FiniteIdeal R) (hn : 0 < n) :
    Separates A n [M,B] K := by
  have u : SmoothFlag [M,B] := .cons a (.cons c .nil)
  apply u.separates g _ hc hn (by simp) (by simp [a,b])
  simpa using hd

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
