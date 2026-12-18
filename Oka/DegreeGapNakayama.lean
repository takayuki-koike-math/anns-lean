module

public import Oka.PairedJumpTest
public import Oka.StalkNakayama

/-! Nakayama's lemma on intrinsic fibre cohomology. No scalar compatibility with the reduction is needed to test vanishing. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.DegreeGap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Parameter Stein.Open ComplexStalk StalkRing StalkModule Adic Locality LocalAdic Serre Saturation RegularSequence SiteSections Stein.Thickening LocalBase IdealFamily ProperBase
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable {V W : Opens Y} {E : Set Y}
variable {L N' : SheafOfModules.{0} S}
variable (c : ℂ →+* Coeff S ⊤)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (d : ℂ →+* Coeff R ⊤) (a : Atlas A) (b : Atlas B)
variable (hf : ProperSupport f M) (hM : Coherent R M)
variable (hc : (D.map ⊤).comp c = b.scalars) (flat : ∀ x, FlatOver u M d x)
variable (hr : Coherent S (SheafOfModules.unit S)) (hD : ∀ V, Function.Injective (D.map V))
variable (p : Y) (k : FlatAlong u M p d) (q : ℕ)

include c a b hf hM in
theorem reduction_zero {J : Ideal (stalk S p)} {v : M ⟶ N}
    (j : J ≤ maximal D p) (t : TraceChange.Reduces u.σ p q J v) :
    Subsingleton (target f p N q) ↔ Subsingleton (target f p M q) := by
  let _ := StalkRing.ring D p
  let _ := TraceGerm.moduleAt u.σ p M q
  let _ := TraceGerm.moduleAt u.σ p N q
  let _ := TraceFamily.finite u q c p a b hf hM
  constructor
  · intro h
    have e : (⊤ : Submodule (stalk S p) (target f p M q)) = ⊥ :=
      Submodule.eq_bot_of_le_smul_of_le_jacobson J _ Module.Finite.fg_top
        (by
          intro x _
          change x ∈ TraceChange.multiples u.σ p q J M
          rw [← t.2]
          exact LinearMap.mem_ker.mpr (h.elim _ _))
        (j.trans ((StalkRing.jacobson D b p).trans Ideal.jacobson_bot).le)
    refine _root_.subsingleton_of_forall_eq 0 fun x => ?_
    change x ∈ (⊥ : Submodule (stalk S p) (target f p M q))
    rw [← e]
    exact Submodule.mem_top
  intro h
  exact ⟨fun x y => by
    obtain ⟨x,rfl⟩ := t.1 x
    obtain ⟨y,rfl⟩ := t.1 y
    exact congrArg _ (h.elim x y)⟩

abbrev Vanishes (M : SheafOfModules.{0} R) :=
  Subsingleton (target f p (closedCoefficients u d {p} M) q)
end Oka.Grauert.DegreeGap
