module

public import ANNS.ChapterIII.MonomialPanelLabels

/-! # ANNS III.2.71–72. Reassigning at most one coordinate slot to the exceptional label -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2030000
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
variable {b : Aligned D C x m (n+1)} (c : Panel π y b.chart)

variable {A : Set ι} {F : Option ι → Set T.space}

/-- One slot can be reassigned to the new label. Other old labels keep
their old slots wherever they are present. -/
def occupies (s : A ↪ Fin m) (k : Option (Fin m)) : Option ι → Fin m → Prop
  | none, j => k = some j
  | some i, j => k ≠ some j ∧ ∃ h : i ∈ A, s ⟨i,h⟩ = j

theorem unique_label {s : A ↪ Fin m} {k : Option (Fin m)}
    {i i' : Option ι} {j : Fin m}
    (hi : occupies s k i j) (hi' : occupies s k i' j) : i = i' := by
  cases i <;> cases i'
  · rfl
  · exact (hi'.1 hi).elim
  · exact (hi.1 hi').elim
  obtain ⟨_,hh,he⟩ := hi
  obtain ⟨_,hh',he'⟩ := hi'
  exact congrArg (fun l : A => some l.val) (s.injective (he.trans he'.symm))

theorem axes_updated [Finite ι] (s : A ↪ Fin m) (k : Option (Fin m))
    (hc : ∀ i, IsClosed (F i)) (f : model Ω ⟶ T)
    [LocallyRingedSpace.IsOpenImmersion f.val] (p : Ω) (hp : f.val.base p = y)
    (hn : y ∈ F none → ∃ j, k = some j ∧
      ∀ q : Ω, f.val.base q ∈ F none ↔ q.val j = 0)
    (ho : ∀ i, y ∈ F (some i) → ∃ h : i ∈ A, k ≠ some (s ⟨i,h⟩) ∧
      ∀ q : Ω, f.val.base q ∈ F (some i) ↔ q.val (s ⟨i,h⟩) = 0) :
    Nonempty (Axes F y) := by
  have h (i : through F y) :
      ∃ j, occupies s k i.val j ∧ ∀ q : Ω, f.val.base q ∈ F i.val ↔ q.val j = 0 := by
    obtain ⟨_|l,hi⟩ := i
    · exact hn hi
    obtain ⟨hh,hk,he⟩ := ho l hi
    exact ⟨_,⟨hk,hh,rfl⟩,he⟩
  choose j hj he using h
  have hj' : Function.Injective j := by
    intro u v huv
    exact Subtype.ext (unique_label (hj u) (by rw [huv]; exact hj v))
  exact axes_of_local hc f p hp ⟨j,hj'⟩ (fun i => Eventually.of_forall (he i))

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial
