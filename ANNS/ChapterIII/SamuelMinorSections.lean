module

public import ANNS.ChapterIII.SamuelMinorBasis

/-! # ANNS III.2.71–72. A common domain of representatives and openness of units -/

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

open Oka.AnalyticSheaf
open scoped HolStalk
variable {W : Opens Ω} [Fintype σ]

theorem common_sections {a : σ → LocalRing R x} (ha : ∀ j, a j ∈ I.atPoint x) :
    ∃ (V : Opens R.space) (e : x ∈ V) (z : σ → Sections R.space V),
      (∀ j, germAt R e (z j) = a j) ∧
      (∀ y : R.space, ∀ t : y ∈ V, ∀ j, germAt R t (z j) ∈ I.atPoint y) := by
  choose U h b r q using fun j => (I.mem_atPoint _).mp (ha j)
  let V : Opens R.space :=
    ⟨⋂ j, (U j : Set R.space),isOpen_iInter_of_finite fun j => (U j).isOpen⟩
  have g (j : σ) : V ≤ U j := iInter_subset _ j
  have e : x ∈ V := mem_iInter.mpr h
  refine ⟨V,e,fun j => LocalEquation.cut (g j) (b j),?_,?_⟩
  · intro j
    exact (germAt_res (R := R) (g j) e (b j)).trans (q j)
  intro y t j
  exact (germAt_res (R := R) (g j) t (b j)).symm ▸ I.germ_mem (g j t) (r j)

theorem unit_near (hx : x ∈ U) (z : Sections R.space U) (a : IsUnit (germAt R hx z)) :
    ∀ᶠ y in 𝓝 x, ∀ t : y ∈ U, IsUnit (germAt R t z) := by
  let T := R.space.toRingedSpace
  have m : x ∈ T.basicOpen (U := U) z := (T.mem_basicOpen z x hx).mpr a
  filter_upwards [(T.basicOpen (U := U) z).isOpen.eventually_mem m] with y hy
  intro t
  exact (T.mem_basicOpen z y t).mp hy

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
