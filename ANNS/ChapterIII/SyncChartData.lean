module

public import ANNS.ChapterIII.SyncChartCarry

/-! # ANNS III.2.71–72. Descent data for a simultaneous sequence on the auxiliary space -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1560000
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
variable {A M C : FiniteIdeal R} {B H₁ D : FiniteIdeal S}
    {A₁ : FiniteIdeal T} {B₁ : FiniteIdeal L} {P₀ M₀ : FiniteIdeal P} {Q₀ N₀ : FiniteIdeal Q}
    {i : G ⟶ R} {j : G ⟶ S} {f : G ⟶ P} {g : G ⟶ Q}
    {i₁ : G ⟶ T} {j₁ : G ⟶ L} {f₁ : G ⟶ U} {g₁ : G ⟶ V}
    {i₂ : J ⟶ R} {j₂ : J ⟶ S} {f₂ : J ⟶ P} {g₂ : J ⟶ Q}
    {q : G ⟶ J} {j₃ : R ⟶ P} {j₄ : R ⟶ Q} {r₃ : T ⟶ U} {r₄ : T ⟶ V}
    {h : IsComplexManifold R} {h₁ : IsComplexManifold S} {x₀ : R.space}
    {ℬ : Bridges R P} {ℭ : Bridges S Q}
    {ι σ : Type} {ℱ : ι → Set R.space} {ℋ : ι → Set S.space} {𝒞 : ι → Set G.space}
    {Γ : Comparisons R} {Δ : Comparisons S}
attribute [local instance] ClosePair.lOpen ClosePair.rOpen
variable {p : P ⟶ R} {q₀ : Q ⟶ S} {hP : IsComplexManifold P} {hQ : IsComplexManifold Q}
    {ℬ₁ : Bridges T U} {ℭ₁ : Bridges L V}

structure ChartData (n : ℕ) (R P : LocRingSpC) : Type 1 where
  charts : Bridges R P
  ideal : FiniteIdeal R
  manifold : IsComplexManifold R
  covers : charts.Covers (locus ideal.ideal (n+1))

variable {x : ChartData n R P} {y : ChartData n S Q}
    {x₁ : ChartData n T U} {y₁ : ChartData n L V}

namespace ChartData

structure Move (x : ChartData n R P) (x₁ : ChartData n T U)
    (π : T ⟶ R) (φ : U ⟶ P) : Prop where
  parts : AboveParts x.charts x₁.charts π φ
  projects : Projects π (n+1) x.ideal x₁.ideal

def rule (n : ℕ) : LiftRule where
  Data := ChartData n
  chart x x₁ π φ := x.Move x₁ π φ ∧ x₁.ideal = x.ideal.pull π
  blow {_ _ _ _ π φ Z F} x x₁ c _ :=
    CenterOn x.charts x.ideal n Z F ∧ x.Move x₁ π φ ∧
      (Route.blow c).Follow x.ideal (n+1) x₁.ideal

structure Related (x : ChartData n R P) (y : ChartData n S Q)
    (a : Pairs R S) (b : Pairs P Q) : Prop where
  transport : Mutual a
  ideal_eq : a.Keeps x.ideal y.ideal
  link : ChartLink x.charts y.charts x.ideal n a b

namespace Related

theorem flip (v : Related x y a b) : Related y x a.flip b.flip :=
  ⟨v.transport.flip,Pairs.Keeps.flip v.ideal_eq,ChartLink.flip v.link v.ideal_eq⟩

theorem centers (v : Related x y a b) (l : CenterOn x.charts x.ideal n Z F)
    (j : CenterOn y.charts y.ideal n W H) (w : b.Fixed F H) : a.Fixed Z W :=
  ChartLink.centers v.link x.manifold v.ideal_eq x.covers y.covers l j w

theorem move (v : Related x y a b) (m : x.Move x₁ π φ)
    (t : Detached a r) (u : r.Follow x.ideal (n+1) x₁.ideal) :
    Related x₁ y (a.left π) (b.left φ) :=
  ⟨v.transport.left t,t.keeps_left v.transport.forward x.manifold v.ideal_eq u,
    ChartLink.left v.link x.manifold v.transport.forward m.parts m.projects⟩

theorem pair (v : Related x y a b) (m : x.Move x₁ π φ) (w : y.Move y₁ ρ ψ)
    (t : Together a r s) (u : r.Follow x.ideal (n+1) x₁.ideal)
    (f : s.Follow y.ideal (n+1) y₁.ideal) :
    Related x₁ y₁ (a.carry π ρ) (b.carry φ ψ) :=
  ⟨v.transport.carry x.manifold y.manifold t,
    t.keeps v.transport.forward x.manifold y.manifold v.ideal_eq u f,
    ChartLink.carry v.link x.manifold v.transport.forward s m.parts w.parts m.projects⟩

end Related
end ChartData

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
