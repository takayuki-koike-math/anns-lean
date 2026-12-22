module

public import ANNS.ChapterIII.MarkedHypersurfaceInduction

/-! # ANNS III.2.71–72. Use the contact hypersurface itself as the first boundary label. -/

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

variable {W₁ W₂ V₂ : Set S.space} {f : M.ideal.object ⟶ S} {u : T ⟶ S}
    {U₂ : Set T.space} {s₁ : S ⟶ R}

theorem SimpleEquation.as_boundary (w : SimpleEquation M) (g : IsComplexManifold R) :
    Boundary (augmented M.ideal.support (fun _ : Empty => (∅ : Set R.space))) := by
  let D := fun _ : Empty => (∅ : Set R.space)
  have h := Monomial.empty_boundary g
  have e : selected D Finset.univ = ∅ := by
    ext x; simp [D,selected]
  have t : IsClosed (M.ideal.support \ M.ideal.support) := by
    rw [sdiff_self]; exact isClosed_empty
  obtain ⟨b,_⟩ := w.component_stage g (w.smooth g) Subset.rfl t
  have v : Disjoint M.ideal.support (selected D Finset.univ) := by rw [e]; simp
  have eq : augmented M.ideal.support D = after (𝟙 R) D M.ideal.support := by
    funext i
    cases i with
    | none => rfl
    | some j => exact j.elim
  rw [eq]
  exact h.adapted (h.disjoint_center b v) b

theorem CoefficientTransform.adapted_contact (c : CoefficientTransform A n M C)
    (w : AdaptedMaximal d) (hd : ∀ x, localDim R x ≤ ↑(d+1)) (hc : IsCompact K) :
    AdaptedResolution M.ideal.support A (n+1) K :=
  (c.adapted_step (c.equation.as_boundary c.manifold) w hd hc).mono Subset.rfl subset_union_left

theorem Contact.adapted_three (t : Contact g A n M)
    (hd : ∀ x, localDim R x ≤ 3) (hc : IsCompact K) :
    AdaptedResolution M.ideal.support A (n+1) K :=
  ((CoefficientTransform.start t).adapted_three
    (t.toSimpleEquation.as_boundary g) hd hc).mono Subset.rfl subset_union_left

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
