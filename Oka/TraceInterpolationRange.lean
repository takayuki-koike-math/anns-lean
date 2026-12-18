module

public import Oka.TraceInterpolationPoint

/-! Criterion for surjectivity of the global restriction map to a product of possibly different infinitesimal fibres. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceInterpolation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase IdealFamily TraceTower TraceRestriction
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
variable (d : ℂ →+* Coeff R ⊤) {P Q : Ideals S} (l : Local P)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (b : Atlas B) (hs : IsStein B)
variable (hf : ProperSupport f M) (hM : Coherent R M)
variable (r : Remmert.Isolated E) (A' : E → Ideals S)
variable (hA : ∀ y : E, Locality.AtPoint D y.val (A' y y.val))
variable (lA : ∀ y : E, Local (A' y)) (n : E → ℕ)

def evaluate (A' : E → Ideals S) (n : E → ℕ) :
    (under M).H q →+ (∀ y : E, level u q y.val d (A' y) M (n y)) where
  toFun x y := jet u q y.val d (A' y) M (n y) x
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _

include c a b hs hf hM r hA lA in
theorem onto_iff :
    Function.Surjective (evaluate u (M := M) q d A' n) ↔
      ∀ y : E, Function.Surjective (send u q y.val d (A' y) M (n y)) := by
  constructor
  · intro h y v
    let w : ∀ z : E, level u q z.val d (A' z) M (n z) := Function.update 0 y v
    obtain ⟨x,hx⟩ := h w
    exact ⟨value f q y.val M x,(congrFun hx y).trans (Function.update_self ..)⟩
  intro h v
  obtain ⟨x,hx⟩ := (criterion u q c d a b hs hf hM r A' hA lA n v).mpr
    fun y => h y (v y)
  exact ⟨x,funext hx⟩
end Oka.Grauert.TraceInterpolation
