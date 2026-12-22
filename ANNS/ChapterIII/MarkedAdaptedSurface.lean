module

public import ANNS.ChapterIII.MarkedAdaptedHigher

/-! # ANNS III.2.71–72. Every marked ideal on a surface admits an adapted resolution. -/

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

variable {t : Route q k} {H : FiniteIdeal L}

open Monomial
variable {ℱ : ι → Set R.space} {ℰ : σ → Set T.space}

variable {U₀ : Set R.space} {ℋ : ι → Set R.space}

theorem AdaptedResolution.of_surface_bound (g : IsComplexManifold R) (hd : ∀ x, localDim R x ≤ 2)
    (z : Simple R Z) (hc : IsCompact K) (a : MaximalOrder A.ideal (n+1))
    (v : FullBound A (n+1) (K ∩ Higher A (n+1)) k) :
    AdaptedResolution Z A (n+1) K := by
  induction k generalizing R with
  | zero =>
    apply AdaptedResolution.no_higher g z hd hc (Nat.succ_pos _) a (a.surface_smooth g hd)
    exact fun _ hx ht => FullBound.zero_iff.mp v hx.1 ⟨ht,hx⟩
  | succ k ih =>
    generalize em : (Pending A (n+1) K k).ncard = l
    induction l using Nat.strong_induction_on generalizing R with
    | ind l il =>
      rcases eq_empty_or_nonempty (Pending A (n+1) K k) with e | ⟨x,hx⟩
      · exact ih g hd z hc a (Pending.empty.mp e)
      have hn := Nat.succ_pos n
      have ha := a.dense g A.finite
      have H : Dense (locus A.ideal (n+1))ᶜ := ha.mono
        (compl_subset_compl.mpr ((locus_anti A.ideal hn).trans (locus_one _).le))
      have w := a.surface_smooth g hd
      obtain ⟨hp,he⟩ := higher_point g w (hd x) H hx.1.2
      let b : Stage (blowdown g hp) {x} := .point g hp
      have t := (centre_iff g A.finite b.smooth (n := n+1)).mpr
        (singleton_subset_iff.mpr hx.1.2.1)
      obtain ⟨V,U⟩ := FullBound.drop_point g ha hn (FullRegular.surface g hd hn a)
        v hx (higher_finite g w hd H hc) he b t
      rw [em] at U
      have f := Route.blow_follow b t
      apply AdaptedResolution.blow b t (point_respects b)
      refine il _ U (RegularCenter.manifold g b) ?_ ?_ (b.over.proper.isCompact_preimage hc) (f.maximum g a) V rfl
      · intro y
        rw [(Route.blow b).localDim g]
        exact hd _
      exact next_boundary g hp z


theorem adapted_two : AdaptedMaximal 2 := by
  intro R Z A n K z hd hc hn a
  obtain ⟨n,rfl⟩ : ∃ d, n=d+1 := ⟨n-1,by omega⟩
  have g := z.simple.1.1.1
  obtain ⟨k,t⟩ := a.surface_bound g hd hc
  exact AdaptedResolution.of_surface_bound g hd z.simple hc a (t.mono inter_subset_left)

theorem adapted_surface (z : Simple R Z) (hd : ∀ x, localDim R x ≤ 2)
    (hc : IsCompact K) (hn : 0 < n) (a : ∀ x ∈ K, A.atPoint x ≠ ⊥) :
    AdaptedResolution Z A n K :=
  AdaptedMaximal.marked (δ := 2) adapted_two z hd hc hn a

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
