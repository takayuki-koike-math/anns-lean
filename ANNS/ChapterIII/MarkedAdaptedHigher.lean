module

public import ANNS.ChapterIII.MarkedAdaptedPair

/-! # ANNS III.2.71–72. The divisorial case after the isolated centers have disappeared. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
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

theorem AdaptedResolution.divisor_case (g : IsComplexManifold R)
    (z : Simple R Z) (hd : ∀ x, localDim R x ≤ 2) (hc : IsCompact K)
    (hn : 0 < n) (a : MaximalOrder A.ideal n)
    (w : Smooth R (locus A.ideal n)) (e : PureCodim R (locus A.ideal n) 1) :
    AdaptedResolution Z A n K := by
  obtain ⟨M,b,f⟩ := simple_support g w e
  exact (b.adapted_surface g hd z hc).congr (Equivalent.symm (simple_equiv g a hn b f))

theorem AdaptedResolution.window (g : IsComplexManifold R)
    (z : Simple R Z) (hd : ∀ x, localDim R x ≤ 2) (hc : IsCompact K)
    (hn : 0 < n) (a : MaximalOrder A.ideal n)
    (w : Smooth R (locus A.ideal n))
    (j : S ⟶ R) [LocallyRingedSpace.IsOpenImmersion j.val]
    (t : K ⊆ range j.val.base) (v : ∀ y, j.val.base y ∉ Higher A n) :
    AdaptedResolution Z A n K := by
  have d : ∀ y, localDim S y ≤ 2 := by
    intro y
    rw [← Dimension.open_eq j]
    exact hd _
  have u : PureCodim S (locus (A.pull j).ideal n) 1 := by
    intro y hy
    by_contra f
    have b : y ∈ Higher (A.pull j) n := ⟨hy,f⟩
    rw [higher_pull] at b
    exact v y b
  have s : Smooth S (locus (A.pull j).ideal n) := by
    rw [A.locus_pull]
    exact smooth_pull j w
  exact AdaptedResolution.shrink j t (AdaptedResolution.divisor_case (A := A.pull j)
    (OpenRestriction.manifold j g) (OpenRestriction.simple j z) d
    (compact_preimage_open j t hc) hn (a.pull j) s u)

theorem AdaptedResolution.no_higher (g : IsComplexManifold R)
    (z : Simple R Z) (hd : ∀ x, localDim R x ≤ 2) (hc : IsCompact K)
    (hn : 0 < n) (a : MaximalOrder A.ideal n)
    (w : Smooth R (locus A.ideal n)) (e : Higher A n ⊆ Kᶜ) :
    AdaptedResolution Z A n K := by
  let U : Opens R.space := ⟨_,(higher_closed g w).isOpen_compl⟩
  let j := inclusion R U
  have t : K ⊆ range j.val.base := by
    rw [OpenLift.incl_range]
    exact fun _ hx h => e h hx
  exact AdaptedResolution.window g z hd hc hn a w j t (fun y => y.property)


end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
