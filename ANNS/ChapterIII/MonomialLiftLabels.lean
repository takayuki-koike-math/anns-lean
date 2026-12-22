module

public import ANNS.ChapterIII.MonomialLiftPositions

/-! # ANNS III.2.71–72. Preserving the chosen generators of all boundary germs on lifting. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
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

theorem Boundary.lift_labels [Finite ι] (b : Boundary (augmented M.ideal.support D))
    (w : SimpleEquation M) (q : M.ideal.base)
    (a : LocalBasis (inverse M.ideal.inclusionMap D) q d) :
    ∃ s : Fin d → LocalRing R q.val, M.ideal.germRestrict q ∘ s = a.param ∧
      ∀ i : through D q.val, (vanishing R (D i.val)).atPoint q.val = Ideal.span {s (a.slot i)} := by
  let := M.ideal.local_stalk q
  let f := M.ideal.germRestrict q
  let l : through D q.val ↪ Fin d := a.slot
  let u (i : through D q.val) := (vanishing R (D i.val)).atPoint q.val
  refine lift_family f (M.ideal.germRestrict_surjective q) a.param l u ?_ ?_ ?_ ?_
  · intro i
    obtain ⟨z,_,e⟩ := (line_iff.mpr (Labels.simple b.forget i.val).invertible).generator q.val
    exact ⟨⟨z,e⟩⟩
  · intro i
    exact (Labels.idealOf b.forget i.val).ideal.mem_support.mp (by
      rw [Labels.support]
      exact i.property)
  · intro i
    rw [show Ideal.map f (u i) = _ from (b.slice_at w i.val q).symm]
    have h := b.on_slice w
    apply (Labels.simple h i.val).order.exact
    rw [locus_one,Labels.support]
    exact i.property
  intro i
  exact (b.slice_at w i.val q).symm.trans (a.equation i)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial
