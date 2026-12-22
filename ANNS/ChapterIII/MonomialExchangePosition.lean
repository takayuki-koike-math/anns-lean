module

public import ANNS.ChapterIII.MonomialExchangeIndependent

/-! # ANNS III.2.71–72. Place the new hypersurface in an unoccupied normal slot. -/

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


open Dimension Along
variable {α : Type} {z : O} {l : α ↪ Fin d} {s : Fin d → O}

def fillPosition (W : Set R.space) (l : through D x ↪ Fin d) (p : Fin d)
    (h : ∀ j, l j ≠ p) : through (augmented W D) x ↪ Fin d where
  toFun
    | ⟨none,_⟩ => p
    | ⟨some i,h⟩ => l ⟨i,h⟩
  inj' := by
    rintro ⟨_|i,hi⟩ ⟨_|j,hj⟩ e
    · rfl
    · exact (h ⟨j,hj⟩ e.symm).elim
    · exact (h ⟨i,hi⟩ e).elim
    have a : (⟨i,hi⟩ : through D x) = ⟨j,hj⟩ := l.injective e
    exact Subtype.ext (congrArg Option.some (congrArg Subtype.val a))

theorem fill_equations (l : through D x ↪ Fin d) (s : Fin d → LocalRing R x)
    (z : LocalRing R x) (p : Fin d) (h : ∀ j, l j ≠ p)
    (e : (vanishing R W).atPoint x = Ideal.span {z})
    (v : ∀ j : through D x, (vanishing R (D j.val)).atPoint x = Ideal.span {s (l j)})
    (i : through (augmented W D) x) :
    (vanishing R (augmented W D i.val)).atPoint x =
      Ideal.span {Function.update s p z (fillPosition W l p h i)} := by
  rcases i with ⟨_|j,hj⟩
  · change (vanishing R W).atPoint x = Ideal.span {Function.update s p z p}
    rwa [Function.update_self]
  change (vanishing R (D j)).atPoint x = Ideal.span {Function.update s p z (l ⟨j,hj⟩)}
  rw [Function.update_of_ne (h _)]
  exact v ⟨j,hj⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial
