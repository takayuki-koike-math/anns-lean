module

public import ANNS.ChapterIII.MarkedContactCharts

/-! # ANNS III.2.71–72. Independent first-order classes and passage to a quotient -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2250000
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

variable {O O' : Type} [CommRing O] [CommRing O'] {I₀ J₀ P₀ : Ideal O} {I₁ : Ideal O'}

/-- At least d independent classes from I modulo P, expressed by successively
adjoining one generator outside the span of those already chosen. -/
def IndependentClasses (I : Ideal O) : Ideal O → ℕ → Prop
  | _,0 => True
  | P,d+1 => ∃ z ∈ I, z ∉ P ∧ IndependentClasses I (P ⊔ Ideal.span {z}) d

namespace IndependentClasses

theorem monotone (v : IndependentClasses I₀ P₀ d)
    (e : ∀ z ∈ I₀, z ∉ P₀ → z ∈ J₀) : IndependentClasses J₀ P₀ d := by
  induction d generalizing P₀ with
  | zero => trivial
  | succ d ih =>
    obtain ⟨z,hz,h,w⟩ := v
    exact ⟨z,e z hz h,h,ih w (fun a ha t => e a ha fun q => t (Ideal.mem_sup_left q))⟩

theorem map (v : IndependentClasses I₀ P₀ d)
    (f : O →+* O') (hf : Function.Surjective f) (h : RingHom.ker f ≤ P₀) :
    IndependentClasses (Ideal.map f I₀) (Ideal.map f P₀) d := by
  induction d generalizing P₀ with
  | zero => trivial
  | succ d ih =>
    obtain ⟨z,hz,e,w⟩ := v
    refine ⟨f z,Ideal.mem_map_of_mem f hz,?_,?_⟩
    · intro u
      have a : z ∈ Ideal.comap f (Ideal.map f P₀) := u
      rw [Ideal.comap_map_of_surjective _ hf,← RingHom.ker_eq_comap_bot,
        sup_eq_left.mpr h] at a
      exact e a
    have a := ih w (h.trans le_sup_left)
    rwa [Ideal.map_sup,Ideal.map_span,Set.image_singleton] at a

theorem first (v : IndependentClasses I₀ P₀ (d+1)) : ¬ I₀ ≤ P₀ := by
  obtain ⟨z,a,w,_⟩ := v
  exact fun t => w (t a)

end IndependentClasses

def LinearRankAtLeast {O : Type} [CommRing O] [IsLocalRing O] (I : Ideal O) (d : ℕ) : Prop :=
  IndependentClasses I (maximalIdeal O ^ 2) d

theorem LinearRankAtLeast.map [IsLocalRing O] [IsLocalRing O']
    (v : LinearRankAtLeast I₀ d) (f : O →+* O') (hf : Function.Bijective f) :
    LinearRankAtLeast (Ideal.map f I₀) d := by
  have w : RingHom.ker f ≤ maximalIdeal O ^ 2 := by
    rw [(RingHom.injective_iff_ker_eq_bot f).mp hf.injective]
    exact bot_le
  have e := IndependentClasses.map v f hf.surjective w
  rwa [Ideal.map_pow,map_maximalIdeal_of_surjective _ hf.surjective] at e

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
