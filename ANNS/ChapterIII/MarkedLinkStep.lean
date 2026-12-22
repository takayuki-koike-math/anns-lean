module

public import ANNS.ChapterIII.MarkedLinkDense

/-! # ANNS III.2.71–72. Equivariant dimension drop with global invariant contact including all zero components. -/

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

theorem CoefficientTransform.invariant_step [Fintype ι] (c : CoefficientTransform A n M C)
    (z : Boundary (augmented M.ideal.support ℱ))
    (w : EquivariantMaximal d) (hd : ∀ x, localDim R x ≤ ↑(d+1)) (hc : IsCompact K)
    (e : Γ.Generated) (m : Γ.Keeps M) (h : Γ.Keeps C) (l : Γ.Labels ℱ) :
    EquivariantResolution Γ (M.ideal.support ∪ selected ℱ Finset.univ) A (n+1) K := by
  have v : Γ.Fixed (locus A.ideal (n+1)) := by
    rw [Equivalent.loci c.equivalent]
    exact h.order _
  obtain ⟨F,b,t,j,p,_,d₀⟩ := c.equation.remove_fixed c.manifold
    (analytic_locus c.manifold A.finite (n+1)) m.support v
  have a := (centre_iff c.manifold A.finite b.smooth).mpr j
  have r : Respects R (M.ideal.support ∪ selected ℱ Finset.univ) F := c.respects_cartier z b j
  apply EquivariantResolution.blow b a r p
  rw [← z.augmented_preimage c.equation b (c.along_contact a)]
  have u := c.up b a
  apply u.invariant_of_dense (z.augmented_up c.equation b _ r) w hd hc
    (e.blow c.manifold b p) (m.up e c.manifold b p _) (h.up e c.manifold b p _) (l.after_blow e b p)
  apply u.dense_restriction
  change (M.up b t).ideal.support ⊆ closure ((M.up b t).ideal.support \
    locus (A.up b a).ideal (n+1))
  rw [d₀]
  exact closure_mono fun _ hx => ⟨subset_closure hx,
    fun u => hx.2 (a.locus_up c.manifold A.finite b u)⟩

theorem Contact.invariant_step [Fintype ι] (c : Contact h A n M)
    (z : Boundary (augmented M.ideal.support ℱ))
    (w : EquivariantMaximal d) (hd : ∀ x, localDim R x ≤ ↑(d+1)) (hc : IsCompact K)
    (e : Γ.Generated) (m : Γ.Keeps M) (a : Γ.Keeps A) (l : Γ.Labels ℱ) :
    EquivariantResolution Γ (M.ideal.support ∪ selected ℱ Finset.univ) A (n+1) K :=
  (CoefficientTransform.start c).invariant_step z w hd hc e m (a.coefficient h n) l

theorem Contact.invariant_surface [Fintype ι] (c : Contact h A n M)
    (z : Boundary (augmented M.ideal.support ℱ))
    (hd : ∀ x, localDim R x ≤ 2) (hc : IsCompact K)
    (e : Γ.Generated) (m : Γ.Keeps M) (a : Γ.Keeps A) (l : Γ.Labels ℱ) :
    EquivariantResolution Γ (M.ideal.support ∪ selected ℱ Finset.univ) A (n+1) K := by
  apply c.invariant_step z (d := 1) _ _ hc e m a l
  · rw [show ((1 : ℕ) : Dimension.Value) = 1 by simp]
    exact equivariant_one
  simpa using hd

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
