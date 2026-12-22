module

public import ANNS.ChapterIII.SamuelMixInsert

/-! # ANNS III.2.71–72. Equivariant resolution of every finite mixture -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 865000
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

variable {V₀ : ι → FiniteIdeal R} {d₁ : ι → ℕ} {s₀ : Finset ι}

theorem mixture (h : IsComplexManifold R) (a : Γ.Keeps A) (p : Dense A.ideal.supportᶜ)
    (v : ∀ i, Γ.Keeps (V₀ i)) (g : ∀ i, 0 < d₁ i) (s₀ : Finset ι) :
    ∃ (M : FiniteIdeal R) (n : ℕ), Mixture Γ A V₀ d₁ s₀ M n := by
  induction s₀ using Finset.induction_on with
  | empty => exact ⟨_,_,Mixture.start a p V₀ d₁⟩
  | @insert i s hi ih =>
    obtain ⟨M,n,u⟩ := ih
    exact ⟨_,_,u.insert h i hi (v i) (g i)⟩

theorem Mixture.resolve (p : Mixture Γ A V₀ d₁ s₀ M n)
    (g : Γ.Generated) (z : FixedBoundary Γ Z) (c : IsCompact K) :
    EquivariantResolution Γ Z M n K :=
  resolve_marked g z p.kept c p.positive
    fun x _ => stalk_ne_bot p.dense (M.ideal.finite_iff.mp M.finite x)

theorem Mixture.split_all [Fintype ι] (p : Mixture Γ A V₀ d₁ Finset.univ M n)
    (f : r.Follow M n N) :
    ∃ (D : FiniteIdeal T) (E : ι → FiniteIdeal T),
      r.Follow A 1 D ∧ (∀ i, r.Follow (V₀ i) (d₁ i) (E i)) ∧
        ∀ y : T.space, y ∈ locus N.ideal n ↔ y ∈ locus D.ideal 1 ∧
          ∀ i, y ∈ locus (E i).ideal (d₁ i) := by
  simpa only [Finset.mem_univ,forall_true_left] using p.split f

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
