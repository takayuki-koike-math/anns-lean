module

public import ANNS.ChapterIII.MarkedSymmetryMatching

/-! # ANNS III.2.71–72. Open comparisons between different ambient spaces and different modifications -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1260000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
open ANNS.ChapterIII.Coherence OpenRestriction PointPrincipal Crossings
open StrictBlowup RegularCenter Along Monomial Reduction
attribute [local instance] OpenLift.incl_open IdentityGluing.Square.immersion
variable {R S T L G N Q P : LocRingSpC} {n m k d l : ℕ} {ι σ : Type}
variable {π : T ⟶ R} {ρ : L ⟶ S} {τ : N ⟶ T} {θ : Q ⟶ L}
variable {i : G ⟶ R} {j : G ⟶ S} {f : G ⟶ T} {g : G ⟶ L} {q : P ⟶ G}
variable {Z K U : Set R.space} {W E V : Set S.space} {X : Set T.space} {Y : Set L.space}
variable {A M : FiniteIdeal R} {B H₁ : FiniteIdeal S} {C : FiniteIdeal T} {D : FiniteIdeal L}
variable {r : Route π k} {s : Route ρ l} {t : Route τ d} {u : Route θ m}
variable {F : ι → Set R.space} {H : ι → Set S.space}

/-- Comparisons between two different presentations. The common test
object may be changed without losing the comparison. -/
structure Pairs (R S : LocRingSpC) where
  relates : ∀ {G : LocRingSpC}, (G ⟶ R) → (G ⟶ S) → Prop
  precomp : ∀ {G P : LocRingSpC} {i : G ⟶ R} {j : G ⟶ S}, relates i j →
    ∀ q : P ⟶ G, relates (q ≫ i) (q ≫ j)

namespace Pairs
variable (a : Pairs R S)

def flip : Pairs S R where
  relates i j := a.relates j i
  precomp h q := a.precomp h q

def left (π : T ⟶ R) : Pairs T S where
  relates f j := a.relates (f ≫ π) j
  precomp h q := by rw [Category.assoc]; exact a.precomp h q

def right (ρ : L ⟶ S) : Pairs R L where
  relates i g := a.relates i (g ≫ ρ)
  precomp h q := by rw [Category.assoc]; exact a.precomp h q

def carry (π : T ⟶ R) (ρ : L ⟶ S) : Pairs T L := (a.left π).right ρ

def Fixed (Z : Set R.space) (W : Set S.space) : Prop :=
  ∀ {G : LocRingSpC} {i : G ⟶ R} {j : G ⟶ S}
    [LocallyRingedSpace.IsOpenImmersion i.val] [LocallyRingedSpace.IsOpenImmersion j.val],
    a.relates i j → i.val.base ⁻¹' Z = j.val.base ⁻¹' W

def Keeps (A : FiniteIdeal R) (B : FiniteIdeal S) : Prop :=
  ∀ {G : LocRingSpC} {i : G ⟶ R} {j : G ⟶ S}
    [LocallyRingedSpace.IsOpenImmersion i.val] [LocallyRingedSpace.IsOpenImmersion j.val],
    a.relates i j → A.pull i = B.pull j

def Labels (F : ι → Set R.space) (H : ι → Set S.space) : Prop :=
  ∀ i, a.Fixed (F i) (H i)

/-- A comparison for which the second leg is a route factors through a
pair of open immersions. -/
def Generated : Prop :=
  ∀ {G : LocRingSpC} {i : G ⟶ R} {j : G ⟶ S} {k : ℕ}, a.relates i j → Route j k →
    ∃ (P : LocRingSpC) (i₀ : P ⟶ R) (j₀ : P ⟶ S) (q : G ⟶ P),
      LocallyRingedSpace.IsOpenImmersion i₀.val ∧ LocallyRingedSpace.IsOpenImmersion j₀.val ∧
      a.relates i₀ j₀ ∧ i = q ≫ i₀ ∧ j = q ≫ j₀

theorem flip_flip : a.flip.flip = a := rfl

theorem carry_comp (π : T ⟶ R) (ρ : L ⟶ S) (τ : N ⟶ T) (θ : Q ⟶ L) :
    (a.carry π ρ).carry τ θ = a.carry (τ ≫ π) (θ ≫ ρ) := by
  unfold carry left right
  congr

theorem left_comp (π : T ⟶ R) (τ : N ⟶ T) :
    (a.left π).left τ = a.left (τ ≫ π) := by
  unfold left
  congr

theorem right_comp (ρ : L ⟶ S) (θ : Q ⟶ L) :
    (a.right ρ).right θ = a.right (θ ≫ ρ) := by
  unfold right
  congr

theorem left_id : a.left (𝟙 R) = a := by unfold left; simp
theorem right_id : a.right (𝟙 S) = a := by unfold right; simp

end Pairs

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
