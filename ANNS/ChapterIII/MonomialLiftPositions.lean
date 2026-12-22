module

public import ANNS.ChapterIII.MonomialLiftQuotient

/-! # ANNS III.2.71–72. Respecting the old slots when adding a transverse hypersurface. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1450000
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

def extendPosition (Z : Set R.space) (l : through D x ↪ Fin d) :
    through (augmented Z D) x ↪ Fin (d+1) where
  toFun
    | ⟨none,_⟩ => Fin.last d
    | ⟨some i,h⟩ => (l ⟨i,h⟩).castSucc
  inj' := by
    rintro ⟨_|i,hi⟩ ⟨_|j,hj⟩ e
    · rfl
    · exact (Fin.castSucc_ne_last _ e.symm).elim
    · exact (Fin.castSucc_ne_last _ e).elim
    have a : (⟨i,hi⟩ : through D x) = ⟨j,hj⟩ :=
      l.injective (Fin.castSucc_injective d e)
    exact Subtype.ext (congrArg Option.some (congrArg Subtype.val a))

theorem extend_equations (l : through D x ↪ Fin d)
    (s : Fin d → LocalRing R x) (z : LocalRing R x)
    (v : ∀ i : through D x, (vanishing R (D i.val)).atPoint x = Ideal.span {s (l i)})
    (e : (vanishing R Z).atPoint x = Ideal.span {z}) (i : through (augmented Z D) x) :
    (vanishing R (augmented Z D i.val)).atPoint x =
      Ideal.span {appendParameter s z (extendPosition Z l i)} := by
  rcases i with ⟨_|j,hj⟩
  · change (vanishing R Z).atPoint x = Ideal.span {appendParameter s z (Fin.last d)}
    simpa [appendParameter] using e
  change (vanishing R (D j)).atPoint x = Ideal.span {appendParameter s z (l ⟨j,hj⟩).castSucc}
  simpa [appendParameter] using v ⟨j,hj⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial
