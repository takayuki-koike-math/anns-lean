module

public import ANNS.ChapterIII.MarkedLinkShrink

/-! # ANNS III.2.71–72. Transporting the invariant center and comparison across the ambient blowup. -/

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

variable {t : Route q k}

open Monomial
variable {ℱ : ι → Set R.space} {ℰ : σ → Set T.space}

variable {U₀ : Set R.space} {ℋ : ι → Set R.space}

variable {Z₁ Z₂ W₁ W₂ Y₁ Y₂ : Set R.space} {p : ι}
variable {φ ψ χ : T ⟶ R} {Q Q' : Ideal (LocalRing T y)}
variable {f f' : S ⟶ T} {z : S.space} {H₂ C₁ : FiniteIdeal T}
    {B₁ : FiniteIdeal R} {V₂ : Set S.space}

variable {i₁ i₂ : S ⟶ R} {j₁ j₂ : L ⟶ T}
variable {Γ Λ : Comparisons R} {Δ₁ : Comparisons T}
variable {Γ₀ : Comparisons S}
variable {𝒟 : σ → Set R.space} {α : Type} {𝒜 : α → Set R.space}
attribute [local instance] Axes.immersion
open Threshold
variable {u : ι → ℕ} {E₀ : Faces ι}
variable {f₀ : M.ideal.object ⟶ S} {f₁ : N.ideal.object ⟶ L}
    {a : N.ideal.object ⟶ M.ideal.object}
    {l₁ l₂ : G.ideal.object ⟶ M.ideal.object} {Δ₀ : Comparisons L}
variable {W₁ W₂ : Set S.space}

theorem InvariantLift.blow (b : Stage q W₁) (a : AlongCenter P.ideal W₁ m)
    (z : Labelled S W) (w : Respects S W W₁)
    (w' : Γ₀.Fixed W₁)
    (v : InvariantLift (Γ₀.carry q) (q.val.base ⁻¹' (W ∪ W₁)) (P.up b a) m (q.val.base ⁻¹' V₂)) :
    InvariantLift Γ₀ W P m V₂ := by
  intro R Γ A M C K n ι _ ℱ f hf em c u he hk hw g tm link
  subst m
  let X := f.val.base ⁻¹' W₁
  have s : Smooth M.ideal.object X := smooth_pull f b.smooth
  have d : Dense Xᶜ := dense_open f b.over.downstairs
  have t : AlongCenter (C.pull M.ideal.inclusionMap).ideal X (factorial (n+1)) := by
    rw [he]
    exact a.restrict f
  have r : Respects R (M.ideal.support ∪ selected ℱ Finset.univ)
      (M.ideal.inclusionMap.val.base '' X) :=
    u.lift_respects c.equation s.1 (Respects.mono (z.pull_center w f) hw)
  obtain ⟨T,π,p,_⟩ := RegularCenter.step c.manifold (smooth_image M s)
    (c.dense.mono (compl_subset_compl.mpr (inside_ambient M X)))
  have e := (c.centre s).mp t
  obtain ⟨l,y,hl,hE⟩ := c.induced s d t p
  obtain ⟨j,hj,ej,hy⟩ := FiniteIdeal.stage_chart b y he a t
  have fix : Γ.Fixed (centerImage M f W₁) := link.fixed tm w'
  apply EquivariantResolution.blow p e r fix
  rw [← u.augmented_preimage c.equation p (c.along_contact e)]
  refine v j rfl (c.up p e) (u.augmented_up c.equation p _ r)
    (hE.trans hy) (slice_preimage hl ej hk) ?_ (g.blow c.manifold p fix)
    (tm.up g c.manifold p fix _) (link.carry g (.blow p) hl ej)
  rw [u.forget.selected_after]
  exact slice_preimage hl ej (slice_center_preimage W₁ hw)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
