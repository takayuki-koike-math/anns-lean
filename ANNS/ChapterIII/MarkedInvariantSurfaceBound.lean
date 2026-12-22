module

public import ANNS.ChapterIII.MarkedInvariantSurfaceDivisor

/-! # ANNS III.2.71–72. Simultaneous blowups of higher points until only the divisorial part remains. -/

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
open Branches
variable {U₁ : Set R.space}

theorem EquivariantResolution.of_surface_bound
    (g : IsComplexManifold R) (v : Γ.Generated) (z : FixedBoundary Γ Z)
    (t : Γ.Keeps A) (hd : ∀ x, localDim R x ≤ 2) (hc : IsCompact K)
    (a : MaximalOrder A.ideal (n+1)) (f : FullBound A (n+1) (K ∩ Higher A (n+1)) k) :
    EquivariantResolution Γ Z A (n+1) K := by
  induction k generalizing R with
  | zero =>
    apply no_higher (d := 1) _ g v z t _ hc a (a.surface_smooth g hd)
    · exact fun _ h u => FullBound.zero_iff.mp f h.1 ⟨u,h⟩
    · rw [show ((1 : ℕ) : Dimension.Value) = 1 by simp]
      exact equivariant_one
    simpa using hd
  | succ k ih =>
    have w := a.surface_smooth g hd
    have hn := Nat.succ_pos n
    have ha := a.dense g A.finite
    have h : Dense (locus A.ideal (n+1))ᶜ := ha.mono
      (compl_subset_compl.mpr ((locus_anti A.ideal hn).trans (locus_one _).le))
    have e : ∀ x ∈ Higher A (n+1), locus A.ideal (n+1) =ᶠ[𝓝 x] Higher A (n+1) :=
      fun x hx => higher_near g w (hd x) h hx
    have p : Higher A (n+1) ⊆ locus A.ideal (n+1) := fun _ hx => hx.1
    have s := smooth_closed_part w (higher_closed g w) p e
    have q := h.mono (compl_subset_compl.mpr p)
    obtain ⟨T,π,b,_⟩ := RegularCenter.step g s q
    have l := (centre_iff g A.finite s).mpr p
    have r : Respects R Z (Higher A (n+1)) := Respects.discrete q (higher_discrete g w hd h)
    have y : Γ.Fixed (Higher A (n+1)) := t.higher _
    apply blow b l r y
    refine ih (RegularCenter.manifold g b) (v.blow g b y) (z.next v b r y)
      (t.up v g b y l) ?_ (b.over.proper.isCompact_preimage hc)
      ((Route.blow_follow b l).maximum g a)
      (FullBound.drop_higher g ha hn (FullRegular.surface g hd hn a) f e b l)
    intro x
    rw [(Route.blow b).localDim g]
    exact hd _

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
