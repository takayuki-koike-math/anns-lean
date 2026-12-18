module

public import Oka.TraceRestrictionGluing

/-! On a Stein base, global classes are exactly the locally representable families of classes for the inverse-image sheaves on all fibres. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceRestriction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase LerayBoundary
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
variable (a : Atlas A) (b : Atlas B) (H : IsStein B)
variable (hf : ProperSupport f M) (hM : Coherent R M)
include u c a b H hf hM

theorem ext (x y : (under M).H q) :
    x = y ↔ ∀ p, restrict f p M q x = restrict f p M q y :=
  detect u.σ c M hf q (Leray.bijective q u a b H hf hM).injective x y

theorem ext_on (he : moduleSupport (im u.σ M q) ⊆ E) (x y : (under M).H q) :
    x = y ↔ ∀ p ∈ E, restrict f p M q x = restrict f p M q y := by
  rw [ext u q c a b H hf hM]
  refine ⟨fun e p _ => e p,fun e p => ?_⟩
  by_cases hp : p ∈ E
  · exact e p hp
  have ht : p ∉ moduleSupport (im u.σ M q) := fun h => hp (he h)
  rw [← comparison u.σ c p M hf,← comparison u.σ c p M hf]
  exact congrArg (SupportTrace.equiv u.σ c p M hf q)
    ((germ_zero c ht _).trans (germ_zero c ht _).symm)

theorem stein (v : ∀ p, target f p M q) :
    (∃! x, ∀ p, restrict f p M q x = v p) ↔ Representable u.σ c M hf q v := by
  rw [← realizes u.σ c M hf q (Leray.bijective q u a b H hf hM).surjective]
  exact ⟨fun h => h.exists,fun ⟨x,hx⟩ => ⟨x,hx,fun y hy =>
    (ext u q c a b H hf hM y x).mpr fun p => (hy p).trans (hx p).symm⟩⟩
end Oka.Grauert.TraceRestriction
