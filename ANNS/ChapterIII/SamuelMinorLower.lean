module

public import ANNS.ChapterIII.SamuelMinorAnalytic

/-! # ANNS III.2.71–72. Analytic lower semicontinuity and compact extrema of the profile -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2280000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel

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

open ComplexTangent
variable {H₀ : ℕ → ℕ} {p : Ω}
variable {Γ : Comparisons R}

attribute [local instance] modelRing

theorem lower_model (A : FiniteIdeal (model Ω)) : LowerRanks (ranks A) := by
  intro x k
  obtain ⟨τ,f,t,z,b,ht,hz,u⟩ :=
    (modelAxes (Ω := Ω) x).exists_basis_minor MonomialOrder.lex (A.atPoint x) k
  obtain ⟨V,hv,s,q,e⟩ := common_sections (I := A.ideal) hz
  obtain ⟨g,d⟩ := minor_section (Ω := Ω) s t
  have a : IsUnit (germAt (model Ω) hv g) := by
    rw [d,funext q]
    exact u
  filter_upwards [V.isOpen.eventually_mem hv,unit_near hv g a] with y hy r
  have p := r hy
  rw [d] at p
  exact b.ge.trans ((modelAxes (Ω := Ω) y).minor_rank ht (e y hy) p)

theorem lower_ranks (A : FiniteIdeal R) (h : IsComplexManifold R) :
    LowerRanks (ranks A) :=
  lower_of_charts h A fun _ _ _ _ => lower_model _

theorem minimum (a : PresentationOfSize A n) (c : IsCompact K) (e : K.Nonempty) :
    ∃ H, Realized (Fin n) H ∧ K ⊆ {x | AtLeast (ranks A x) H} ∧ ∃ x ∈ K, ranks A x = H :=
  ranks_minimum a (lower_ranks _ a.manifold) c e

theorem lower_open (a : PresentationOfSize A n) (H : ℕ → ℕ) :
    IsOpen {x | AtLeast (ranks A x) H} :=
  (lower_ranks _ a.manifold).open_bound (fun x => real_at a.manifold (a.pure x) A) H

theorem upper_closed (A : FiniteIdeal R) (h : IsComplexManifold R) (H : ℕ → ℕ) :
    IsClosed {x | AtLeast H (ranks A x)} := by
  have e : {x | Better (ranks A x) H}ᶜ = {x | AtLeast H (ranks A x)} :=
    Set.ext fun x => (not_lt : ¬ toLex H < toLex (ranks A x) ↔ toLex (ranks A x) ≤ toLex H)
  rw [← e]
  exact ((lower_ranks A h).improved H).isClosed_compl

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
