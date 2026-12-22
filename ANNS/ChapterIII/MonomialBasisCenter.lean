module

public import ANNS.ChapterIII.MonomialBasisChart

/-! # ANNS III.2.71–72. A stalkwise criterion for the compatibility of a center with all labels. -/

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

theorem CenterBasis.axes [Finite ι] (h : IsComplexManifold R)
    (a : ∀ i, AnalyticSubset R (D i)) (z : AnalyticSubset R Z)
    (b : CenterBasis D Z x m (n+1)) : Nonempty (CenterAxes D Z x m (n+1)) := by
  obtain ⟨U,j,p,hj,v,t,w,u⟩ := LocalBasis.chart (n := m+n) h a b.toLocalBasis
  have e := u Z (Fin.natAdd m : Fin (n+1) → Fin (m+(n+1))) z b.cut
  obtain ⟨B,l,o,hl,hz,he,hh,g⟩ := reframe p (Equiv.refl (Fin (m+(n+1)))) (e.and (eventually_all.mpr w))
  have hp (q : B) : (show U from l.val.base q).val = q.val := by
    funext i
    rw [g,v,Pi.zero_apply,add_zero]
    rfl
  have eq (q : B) : (l ≫ j).val.base q ∈ Z ↔ Slice.last m (n+1) q.val = 0 := by
    refine (hh q).1.trans ?_
    rw [hp]
    exact ⟨fun a => funext a,fun a i => congrFun a i⟩
  refine ⟨⟨⟨_,l ≫ j,comp_open _ _,o,hz,(congrArg j.val.base he).trans t,eq⟩,b.slot,?_⟩⟩
  intro i q
  refine ((hh q).2 i).trans ?_
  rw [hp]
  rfl

theorem compatible_iff_basis [Finite ι] (b : Boundary D) (z : AnalyticSubset R Z) :
    CompatibleCenter D Z ↔ ∀ x ∈ Z, ∃ m n, Nonempty (CenterBasis D Z x m (n+1)) := by
  constructor
  · intro v x hx
    obtain ⟨m,n,⟨c⟩⟩ := v _ hx
    exact ⟨m,n,c.basis⟩
  intro v x hx
  obtain ⟨m,n,⟨c⟩⟩ := v _ hx
  exact ⟨m,n,c.axes b.manifold b.analytic z⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial
