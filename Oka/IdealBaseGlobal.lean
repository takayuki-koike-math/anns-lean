module

public import Oka.IdealFamilyPresentation
public import Oka.ClosedChangePowers

/-! Globally generated ideal systems, including the vanishing ideal of an arbitrary closed analytic subset on a Stein base. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.IdealFamily
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule Stein.Thickening LocalRank _root_.Oka.Grauert.Uniformity JetInterpolation RegularSequence Parameter Adic ComplexStalk SiteSections
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {M N : SheafOfModules.{0} S} {E : Set Y} {p y : Y} {U V W : Opens Y}
variable {I J : Type}
variable {P Q : Ideals S}

def Global (P : Ideals S) : Prop :=
  ∃ K : Ideal (Coeff S ⊤), AnalyticSets.ext K = P

include D in
theorem Global.at_point (b : Atlas B) (h : Global P) (p : Y) :
    ∃ l : List (Coeff S ⊤), (∀ y, germIdeal y l ≤ P y) ∧ germIdeal p l = P p := by
  obtain ⟨K,rfl⟩ := h
  obtain ⟨l,hk,e⟩ := finite_at D b K p
  exact ⟨l,finite_le hk,e⟩

theorem Global.pow (h : Global P) (n : ℕ) : Global (power D P n) := by
  obtain ⟨K,rfl⟩ := h
  let _ := Adic.ring D
  refine ⟨K ^ n,?_⟩
  funext y
  let _ := StalkRing.ring D y
  exact Ideal.map_pow (StalkRing.global S y) K n

theorem zeros_along (h : IsClosed E) : zeros (Components.along D E) = E := by
  ext y
  refine ⟨fun he => Classical.byContradiction fun k => he (Restriction.exterior D h y k),?_⟩
  intro hy e
  have h1 : (1 : stalk S y) ∈ Components.along D E y := by rw [e]; trivial
  obtain ⟨U,hp,s,t,hg⟩ := h1
  have eq := congrArg (StalkRing.eval D y) hg
  rw [eval_germ,map_one,t _ hy] at eq
  exact zero_ne_one eq

variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (hr : Coherent S (SheafOfModules.unit S))

include D c hr in
theorem Global.local (b : Atlas B) (h : Global P) : Local P := by
  obtain ⟨K,rfl⟩ := h
  exact fromGlobal D c b hr K

include c hr in
theorem along (H : IsStein B) (h : AnalyticSubset B E) :
    Global (Components.along D E) :=
  ⟨Nullstellensatz.zeroIdeal D E,funext (Restriction.vanishing D c H h hr)⟩
end Oka.Grauert.IdealFamily
