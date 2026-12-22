module

public import ANNS.ChapterIII.LocalBlowActive

/-! # ANNS III.2.71–72. Ordered successions of locally finite sequences of blowups -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1030000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC} {n m : ℕ}
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
attribute [local instance] OpenLift.incl_open IdentityGluing.Square.immersion
variable {G N Q P : LocRingSpC} {d k : ℕ} {ι : Type}
variable {π : G ⟶ R} {i : T ⟶ R} {ρ : S ⟶ T} {b : L ⟶ R}
variable {ψ : N ⟶ G} {j : L ⟶ T} {φ : Q ⟶ L} {σ : N ⟶ T}
variable {U V : Opens R.space} {W K Z : Set R.space} {A B : Set T.space}
variable {X : Set G.space}
open Reduction OpenRestriction PointPrincipal Crossings
open Monomial.Separation Parallel
open ANNS.ChapterIII.Coherence
open StrictBlowup RegularCenter

attribute [local instance] Parallel.Family.open_enter
variable {F : Parallel.Family ι R}
variable {H : Parallel.Family ι G}

variable {f : Q ⟶ N}

/-- A succession of n+1 towers. The target of each later tower is the
actual limit of the preceding one. The support is pulled back through
the preceding maps. Trivial stages are allowed as in the definition of
a single tower. -/
inductive Series : {R G : LocRingSpC} → (G ⟶ R) → Set R.space → ℕ → Type 1
  | one {R G : LocRingSpC} {π : G ⟶ R} {W : Set R.space}
      (t : Tower π W) : Series π W 0
  | cons {R G N : LocRingSpC} {π : G ⟶ R} {ψ : N ⟶ G} {W : Set R.space} {n : ℕ}
      (t : Tower π W) (b : Series ψ (π.val.base ⁻¹' W) n) : Series (ψ ≫ π) W (n+1)

theorem series_zero : Nonempty (Series π W 0) ↔ Nonempty (Tower π W) := by
  refine ⟨fun ⟨t⟩ => ?_,fun ⟨t⟩ => ⟨.one t⟩⟩
  cases t with
  | one u => exact ⟨u⟩

theorem series_one : Nonempty (Series π W 1) ↔ TwoTowers π W := by
  constructor
  · rintro ⟨t⟩
    cases t with
    | cons u b => exact ⟨_,_,_,rfl,⟨u⟩,series_zero.mp ⟨b⟩⟩
  rintro ⟨T,i,ρ,rfl,⟨t⟩,⟨s⟩⟩
  exact ⟨.cons t (.one s)⟩

theorem Series.modification (a : Series π W n)
    (w : AnalyticSubset R W) (d : Dense Wᶜ) : ModificationByCenters π W := by
  induction a with
  | one t => exact ⟨t.modification w d,of_tower t⟩
  | @cons R G N π ψ W n t b ih =>
    have u := t.modification w d
    exact ModificationByCenters.compose ⟨u,of_tower t⟩ (ih (analytic_preimage w π) u.dense)

theorem Series.smoothing (a : Series π (singular R) n)
    (h : IsComplexSpace R) (r : Reduced R) (g : IsComplexManifold G) : Smoothing π :=
  ⟨a.modification (SingularLocus.analytic h) (dense_outside h r),g⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups
