module

public import Oka.IdealTowerTest

/-! Naturality of the closed subspace isomorphism. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.IdealFamily
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Parameter Stein.Open ComplexStalk StalkRing StalkModule Adic Locality LocalAdic Serre Saturation RegularSequence SiteSections Components
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable {V W : Opens Y} {E : Set Y}
variable {L N' : SheafOfModules.{0} S}
variable (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (d : ℂ →+* Coeff R ⊤) (a : Atlas A) (b : Atlas B)
variable (H : IsStein B) (hf : ProperSupport f M) (hM : Coherent R M)
variable (hr : Coherent S (SheafOfModules.unit S))
variable {P Q : Ideals S} {v : M ⟶ N}
variable {K : Ideal (Coeff S ⊤)}
variable (hE : AnalyticSubset B E)
variable (flat : ∀ y ∈ E, FlatAlong u M y d)
variable (surj : ∀ y ∈ E, Function.Surjective (FlatFamily.beta u M c a b q y))

variable (hN : Coherent R N) (hNf : ProperSupport f N)
variable (flatN : ∀ y ∈ E, FlatAlong u N y d)
variable (surjN : ∀ y ∈ E, Function.Surjective (FlatFamily.beta u N c a b q y))

def closedMap (s : M ⟶ N) :
    closedCoefficients u d E M ⟶ closedCoefficients u d E N :=
  change T d s hN.1 ((IdealFamily.analytic D b hE).pulled u) le_rfl

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
@[reassoc]
theorem closedMap_comm (s : M ⟶ N) :
    toClosed u d E M ≫ closedMap u d b hE hN s = s ≫ toClosed u d E N :=
  change_comm _ _ _ _ _ _

include a b hf hM hr hE flat surj hN hNf flatN surjN

theorem subspaceIso_natural (s : M ⟶ N) :
    (direct (Restriction.map D E)).map ((Restriction.pullback D c E).map (higher u q s)) ≫
      (subspaceIso u q c d a b hNf hN hr hE flatN surjN).hom =
    (subspaceIso u q c d a b hf hM hr hE flat surj).hom ≫
      higher u q (closedMap u d b hE hN s) := by
  have := Restriction.epi_unit D c hE.closed (Parameter.image u M q)
  rw [← cancel_epi (Restriction.unit D c (Parameter.image u M q) E),
    ← Category.assoc,Restriction.naturality,Category.assoc,subspaceIso_comm,
    subspaceIso_comm_assoc,higher,higher,higher,higher,← Functor.map_comp,
    ← Functor.map_comp,closedMap_comm]
end Oka.Grauert.IdealFamily
