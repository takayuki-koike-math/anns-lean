module

public import ANNS.ChapterIII.MarkedCommonParameters

/-! # ANNS III.2.71–72. Two smooth equations separately transverse to a labelled boundary have a shared complement. -/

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
open Branches Monomial.Parameters
variable {X₀ : Type} [TopologicalSpace X₀] {M₀ : Atlas X₀} {p₀ : X₀}
    {Ω₀ : Opens (H (n+1))} {o : Ω₀}
    {s₀ t₀ : Fin (n+1) → LocalRing R x}

variable {a₀ : model Ω ⟶ R} {p₁ p₂ : Ω}

variable {O : Type} [CommRing O] [IsLocalRing O] {J₀ : Ideal O} {z₀ : O}
    {U₁ : Set R.space}

theorem shared_of_basis (b : Boundary (augmented H₁.ideal.support ℱ))
    (m : SimpleEquation M) (f : SimpleEquation H₁)
    (v : x ∈ M.ideal.support) (w : x ∈ H₁.ideal.support)
    (a : LocalBasis (augmented M.ideal.support ℱ) x (n+1)) :
    Nonempty (SharedParameters ℱ M H₁ x) := by
  obtain ⟨z,I,hz,hi,u⟩ := b.independent_equation w
  have h : H₁.atPoint x = Ideal.span {z} := (f.divisor_at b.manifold w).2.symm.trans hz
  have e : z ∈ maximalIdeal (LocalRing R x) := by
    apply le_maximalIdeal (H₁.ideal.mem_support.mp w)
    change z ∈ H₁.atPoint x
    rw [h]
    exact Ideal.mem_span_singleton_self _
  let k := a.slot (Monomial.head ℱ v)
  obtain ⟨t,tk,tp,gen,genu⟩ := common_complement a.param k a.gen e u
  refine ⟨⟨n,a.dim,t,Function.update t k z,gen,genu,k,?_,?_,?_,?_⟩⟩
  · rw [tk]
    exact (m.divisor_at b.manifold v).2.symm.trans (a.equation (Monomial.head ℱ v))
  · rw [Function.update_self]
    exact h
  · exact fun j hj => Function.update_of_ne hj _ _
  intro i
  let j := a.slot (keep M.ideal.support ℱ x i)
  have hj : j ≠ k := a.slot.injective.ne (keep_ne ℱ v i)
  have he : (vanishing R (ℱ i.val)).atPoint x = Ideal.span {a.param j} :=
    a.equation (keep M.ideal.support ℱ x i)
  have hw := hi i
  rw [he,Ideal.span_singleton_le_iff_mem] at hw
  refine ⟨j,(Function.update_of_ne hj _ _).symm,?_⟩
  rwa [tp j hw]

theorem shared_parameters (a : Boundary (augmented M.ideal.support ℱ))
    (b : Boundary (augmented H₁.ideal.support ℱ))
    (m : SimpleEquation M) (f : SimpleEquation H₁)
    (v : x ∈ M.ideal.support) (w : x ∈ H₁.ideal.support) :
    Nonempty (SharedParameters ℱ M H₁ x) := by
  obtain ⟨c⟩ := a.charts x
  obtain ⟨l⟩ := c.basis
  generalize c.dim = d at l
  cases d with
  | zero => exact Fin.elim0 (l.slot (Monomial.head ℱ v))
  | succ n => exact shared_of_basis b m f v w l

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
