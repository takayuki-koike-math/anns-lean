module

public import ANNS.ChapterIII.MonomialNextTotal
public import ANNS.ChapterIII.MarkedStrictEquation

/-! # ANNS III.2.71–72. The weight-one equation in the updated boundary. -/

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


variable {D' : σ → Set R.space}

theorem Boundary.augmented_up [Fintype ι] (u : Boundary (augmented M.ideal.support D))
    (w : SimpleEquation M) (b : Stage π Z) (a : AlongCenter M.ideal Z 1)
    (v : Respects R (M.ideal.support ∪ selected D Finset.univ) Z) :
    Boundary (augmented (M.up b a).ideal.support (after π D Z)) := by
  rw [← strict_equation u.manifold b w a]
  exact u.augmented_next (v u (selected_augmented _ _).le) b

theorem Boundary.augmented_preimage [Fintype ι] (u : Boundary (augmented M.ideal.support D))
    (w : SimpleEquation M) (b : Stage π Z) (a : AlongCenter M.ideal Z 1) :
    (M.up b a).ideal.support ∪ selected (after π D Z) Finset.univ =
      π.val.base ⁻¹' (M.ideal.support ∪ selected D Finset.univ ∪ Z) := by
  rw [← strict_equation u.manifold b w a]
  exact u.augmented_total π Z

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial
