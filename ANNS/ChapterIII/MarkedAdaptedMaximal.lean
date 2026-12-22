module

public import ANNS.ChapterIII.MarkedAdaptedResidual

/-! # ANNS III.2.71–72. Uniform order bounds near compact sets and the adapted induction statement. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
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

namespace AdaptedMaximal

theorem marked (w : AdaptedMaximal δ) (z : Simple R Z) (hd : ∀ x, localDim R x ≤ δ)
    (hc : IsCompact K) (hn : 0 < n) (a : ∀ x ∈ K, A.atPoint x ≠ ⊥) :
    AdaptedResolution Z A n K := by
  have g := z.1.1.1
  obtain ⟨d,hK⟩ := bounded_near g A.finite hc a
  obtain ⟨V,hV,c⟩ := Labelled.near z hc
  let W : Opens R.space := ⟨_,(analytic_closed (analytic_locus g A.finite (d+1))).isOpen_compl⟩
  let U := V ⊓ W
  let j := inclusion R U
  have he : K ⊆ range j.val.base := by
    rw [OpenLift.incl_range]
    exact subset_inter hV hK
  have v : MaximalOrder (A.pull j).ideal d :=
    (MaximalOrder.restrict_iff U).mpr inter_subset_right
  have h : range j.val.base ⊆ range (inclusion R V).val.base := by
    rw [OpenLift.incl_range,OpenLift.incl_range]
    exact inter_subset_left
  obtain ⟨l,hl,e⟩ := sub_open _ _ h
  have t : Labelled (R.restrict U) (j.val.base ⁻¹' Z) := by
    rw [← e]
    exact c.pull l
  apply AdaptedResolution.shrink j he
  apply bounded w t _ (compact_preimage_open j he hc) hn v
  intro y
  rw [← Dimension.open_eq j]
  exact hd _

theorem simple (w : AdaptedMaximal δ) : CleanMaximal δ := by
  intro R g Z A n K z hd hc hn a
  obtain ⟨U,hU,c⟩ := Labelled.near z hc
  let i := inclusion R U
  have e : K ⊆ range i.val.base := by rw [OpenLift.incl_range]; exact hU
  have t : ∀ y, localDim (R.restrict U) y ≤ δ := by
    intro y
    rw [← Dimension.open_eq i]
    exact hd _
  exact CleanNear.descend i e (c.realize (w c t (compact_preimage_open i e hc) hn (a.pull i)))

end AdaptedMaximal

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
