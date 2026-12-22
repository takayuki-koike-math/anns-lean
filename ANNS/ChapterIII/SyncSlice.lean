module

public import ANNS.ChapterIII.SyncLiftOrder
public import ANNS.ChapterIII.MarkedLinkStep

/-! # ANNS III.2.71–72. The hypersurface and the comparison of its restricted charts -/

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
variable {R S T L P Q U V N O X Y G J : LocRingSpC} {n m k l d e : ℕ}
variable {π : T ⟶ R} {ρ : L ⟶ S} {φ : U ⟶ P} {ψ : V ⟶ Q}
variable {τ : N ⟶ T} {θ : O ⟶ L} {ξ : X ⟶ U} {η : Y ⟶ V}
variable {Z K : Set R.space} {W E : Set S.space} {F : Set P.space} {H : Set Q.space}
variable {r : Route π k} {s : Route ρ l} {t : Route φ d} {u : Route ψ m}
variable {a : Pairs R S} {b : Pairs P Q}
variable {M A C : FiniteIdeal R} {B D H₁ : FiniteIdeal S}
    {M₁ A₁ C₁ : FiniteIdeal T} {B₁ D₁ H₂ : FiniteIdeal L}
    {i : G ⟶ R} {j : G ⟶ S} {l₁ : J ⟶ M.ideal.object} {l₂ : J ⟶ H₁.ideal.object}
    {f : M.ideal.object ⟶ P} {g : H₁.ideal.object ⟶ Q}
    {h : IsComplexManifold R} {h₁ : IsComplexManifold S}

/-- An ambient equation with an open parametrization of its zero set
in a lower space. -/
structure SliceData (R P : LocRingSpC) : Type 1 where
  equation : FiniteIdeal R
  map : equation.ideal.object ⟶ P
  immersion : LocallyRingedSpace.IsOpenImmersion map.val

attribute [local instance] SliceData.immersion

namespace SliceData

def start (M : FiniteIdeal R) : SliceData R M.ideal.object :=
  ⟨M,𝟙 _,iso_open (Iso.refl _)⟩

def center (x : SliceData R P) (F : Set P.space) : Set R.space :=
  centerImage x.equation x.map F

/-- The two vertical maps and the two inclusion maps commute. -/
def OverMap (x : SliceData R P) (x₁ : SliceData T U) (π : T ⟶ R) (φ : U ⟶ P) : Prop :=
  ∃ u : x₁.equation.ideal.object ⟶ x.equation.ideal.object,
    u ≫ x.equation.ideal.inclusionMap = x₁.equation.ideal.inclusionMap ≫ π ∧
    x₁.map ≫ φ = u ≫ x.map

def rule : LiftRule where
  Data := SliceData
  chart x x₁ π φ := x.OverMap x₁ π φ ∧ x₁.equation = x.equation.pull π
  blow {_ _ _ _ π φ Z F} x x₁ c _ :=
    Z = x.center F ∧ x.OverMap x₁ π φ ∧ (Route.blow c).Follow x.equation 1 x₁.equation

/-- Compatibility is required on all test maps into the common open,
including the closed embeddings of the two hypersurfaces. -/
def Linked (x : SliceData R P) (y : SliceData S Q) (a : Pairs R S) (b : Pairs P Q) : Prop :=
  ∀ {G J : LocRingSpC} {i : G ⟶ R} {j : G ⟶ S}
    [LocallyRingedSpace.IsOpenImmersion i.val] [LocallyRingedSpace.IsOpenImmersion j.val],
    a.relates i j → ∀ (p : J ⟶ G) (l : J ⟶ x.equation.ideal.object) (r : J ⟶ y.equation.ideal.object),
      l ≫ x.equation.ideal.inclusionMap = p ≫ i → r ≫ y.equation.ideal.inclusionMap = p ≫ j →
      b.relates (l ≫ x.map) (r ≫ y.map)

structure Related (x : SliceData R P) (y : SliceData S Q) (a : Pairs R S) (b : Pairs P Q) : Prop where
  left : IsComplexManifold R
  right : IsComplexManifold S
  transport : Mutual a
  ideal_eq : a.Keeps x.equation y.equation
  link : x.Linked y a b

end SliceData

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
