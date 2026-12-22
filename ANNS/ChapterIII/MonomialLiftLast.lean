module

public import ANNS.ChapterIII.MonomialLiftGenerator

/-! # ANNS III.2.71–72. Appending the equation of the distinguished hypersurface to normal coordinates. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial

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
open Adapted OpenRestriction
open StrictBlowup.Product
attribute [local instance] Form.immersion IdentityGluing.Square.immersion
variable {π : T ⟶ R} {ρ : S ⟶ L}


open RegularCenter
variable {ι σ : Type} {D : ι → Set R.space} {C : Finset ι}

attribute [local instance] Axes.immersion

variable {R' : LocRingSpC} {p : Ω} {a : Form R Z x m (n+1)}

attribute [local instance] Panel.immersion
variable {W : Set R.space} {i : ι} {k : ℕ}

open Marked Marked.Divisorial
variable {E : σ → Set R.space} {p₀ : Ω} {s₀ : Finset (Fin m)}
    {f : model Ω ⟶ R}
attribute [local instance] Patch.immersion

variable {j : model Ω ⟶ R} {d : ℕ}

variable {M N : FiniteIdeal R} {P : FiniteIdeal T}
    {q : M.ideal.base} {j₀ : ι}

open SurfaceDescent
variable {O O' : Type} [CommRing O] [CommRing O'] [IsLocalRing O] [IsLocalRing O']
    {J : Ideal O} {V : Set M.ideal.object.space}

def appendParameter {α : Type} (s : Fin n → α) (z : α) : Fin (n+1) → α :=
  Fin.lastCases z s

theorem range_append {α : Type} (s : Fin n → α) (z : α) :
    range (appendParameter s z) = insert z (range s) := by
  ext a
  constructor
  · rintro ⟨i,rfl⟩
    induction i using Fin.lastCases with
    | last => exact Or.inl (by simp [appendParameter])
    | cast j => exact Or.inr ⟨j,by simp [appendParameter]⟩
  rintro (rfl|⟨j,rfl⟩)
  · exact ⟨Fin.last n,by simp [appendParameter]⟩
  exact ⟨j.castSucc,by simp [appendParameter]⟩

theorem append_tail {α : Type} (s : Fin (m+r) → α) (z : α) :
    appendParameter s z ∘ (Fin.natAdd m : Fin (r+1) → Fin (m+(r+1))) =
    appendParameter (s ∘ (Fin.natAdd m : Fin r → Fin (m+r))) z := by
  funext j
  induction j using Fin.lastCases with
  | last =>
    have e : Fin.natAdd m (Fin.last r) = Fin.last (m+r) := rfl
    rw [Function.comp_apply,e]
    simp [Function.comp_def,appendParameter]
  | cast j =>
    have h (k : ℕ) (a : Fin k → α) (i : Fin k) : appendParameter a z i.castSucc = a i := by
      simp [appendParameter]
    exact (h _ _ (Fin.natAdd m j)).trans (h r (s ∘ Fin.natAdd m) j).symm

theorem span_append {A : Type} [CommRing A] (s : Fin n → A) (z : A) :
    Ideal.span (range (appendParameter s z)) = Ideal.span (range s) ⊔ Ideal.span {z} := by
  rw [range_append,Ideal.span_insert,sup_comm]

theorem span_tail {A : Type} [CommRing A] (s : Fin (m+r) → A) (z : A) :
    Ideal.span (range (appendParameter s z ∘ (Fin.natAdd m : Fin (r+1) → Fin (m+(r+1))))) =
    Ideal.span (range (s ∘ (Fin.natAdd m : Fin r → Fin (m+r)))) ⊔ Ideal.span {z} := by
  rw [append_tail,span_append]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial
