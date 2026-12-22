module

public import ANNS.ChapterIII.MonomialSliceMarked

/-! # ANNS III.2.71–72. The restriction of each transverse label is its reduced defining ideal. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1650000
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

theorem Boundary.distinguished (b : Boundary (augmented M.ideal.support D))
    (w : SimpleEquation M) : Labels.idealOf b none = M := by
  apply FiniteIdeal.ext
  intro x
  change (vanishing R M.ideal.support).atPoint x = M.ideal.atPoint x
  rw [w.reduced b.manifold]

theorem Boundary.slice_equation (b : Boundary (augmented M.ideal.support D))
    (w : SimpleEquation M) (i : ι) :
    SimpleEquation ((Labels.idealOf b (some i)).pull M.ideal.inclusionMap) := by
  have v : SmoothFlag [Labels.idealOf b none,Labels.idealOf b (some i)] :=
    Labels.flag (L₀ := [none,some i]) b (by simp)
  rw [b.distinguished w] at v
  exact v.tail.first

theorem Boundary.slice_vanishing (b : Boundary (augmented M.ideal.support D))
    (w : SimpleEquation M) (i : ι) :
    vanishing M.ideal.object (inverse M.ideal.inclusionMap D i) =
      (Labels.idealOf b (some i) |>.pull M.ideal.inclusionMap).ideal := by
  have e := (b.slice_equation w i).reduced (w.manifold b.manifold)
  rw [FiniteIdeal.support_pull,Labels.support] at e
  exact e

theorem Boundary.slice_at (b : Boundary (augmented M.ideal.support D))
    (w : SimpleEquation M) (i : ι) (q : M.ideal.base) :
    (vanishing M.ideal.object (inverse M.ideal.inclusionMap D i)).atPoint q =
      Ideal.map (M.ideal.germRestrict q) ((vanishing R (D i)).atPoint q.val) := by
  rw [b.slice_vanishing w i]
  exact FiniteIdeal.pull_at (Labels.idealOf b (some i)) _ _

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial
