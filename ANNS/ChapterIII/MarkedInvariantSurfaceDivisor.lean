module

public import ANNS.ChapterIII.MarkedInvariantSurfaceDrop

/-! # ANNS III.2.71–72. The divisorial part itself provides invariant contact after shrinking. -/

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

theorem EquivariantResolution.divisor_case (u : EquivariantMaximal d)
    (g : IsComplexManifold R) (v : Γ.Generated) (z : FixedBoundary Γ Z)
    (t : Γ.Keeps A) (hd : ∀ x, localDim R x ≤ ↑(d+1)) (hc : IsCompact K)
    (a : MaximalOrder A.ideal (n+1)) (w : Smooth R (locus A.ideal (n+1)))
    (e : PureCodim R (locus A.ideal (n+1)) 1) :
    EquivariantResolution Γ Z A (n+1) K := by
  obtain ⟨M,b,f⟩ := simple_support g w e
  have p : Γ.Keeps M := Comparisons.Keeps.of_support (by rw [f]; exact t.order _) g b
  have l : Contact g A n M := by
    rw [Nat.add_comm n 1] at a f
    exact a.equation_contact g b f
  exact l.invariant_boundary u z v t p hd hc

theorem EquivariantResolution.no_higher (u : EquivariantMaximal d)
    (g : IsComplexManifold R) (v : Γ.Generated) (z : FixedBoundary Γ Z)
    (t : Γ.Keeps A) (hd : ∀ x, localDim R x ≤ ↑(d+1)) (hc : IsCompact K)
    (a : MaximalOrder A.ideal (n+1)) (w : Smooth R (locus A.ideal (n+1)))
    (e : Higher A (n+1) ⊆ Kᶜ) :
    EquivariantResolution Γ Z A (n+1) K := by
  let U : Opens R.space := ⟨_,(higher_closed g w).isOpen_compl⟩
  let i := inclusion R U
  have h : K ⊆ range i.val.base := by
    rw [OpenLift.incl_range]
    exact fun _ hx h => e h hx
  apply shrink i h
  apply divisor_case u (OpenRestriction.manifold i g) (v.chart i) (z.pull v i)
    (t.pull v (.chart i)) _ (compact_preimage_open i h hc) (a.pull i)
  · rw [A.locus_pull]
    exact smooth_pull i w
  · intro y hy
    by_contra f
    have b : y ∈ Higher (A.pull i) (n+1) := ⟨hy,f⟩
    rw [higher_pull] at b
    exact y.property b
  intro y
  rw [← Dimension.open_eq i]
  exact hd _

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
