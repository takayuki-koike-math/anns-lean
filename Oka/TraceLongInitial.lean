module

public import Oka.TraceLongSequence

/-! The left end of the long exact sequence is injective. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceLong
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase IdealFamily TraceTower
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
variable {C C' : ShortComplex (SheafOfModules.{0} R)} (h : C.ShortExact)
variable (k : ProperSupport f C.X₂) (h₁ : Coherent R C.X₁) (h₂ : Coherent R C.X₂) (h₃ : Coherent R C.X₃)
variable {P Q : Ideals S} (l : Local P)

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
include h in
theorem initial :
    Function.Injective (TraceTower.induced u.σ p 0 C.f) := by
  let t := traceMap f p C.f
  have : Mono t := (CompactTrace.module_exact h (Fiber f p)).mono_f
  have j : Mono (t.hom.app (op ⊤)) := inferInstance
  let e := Sheaf.H.equiv₀ (trace f p C.X₁) (isTerminalTop (α := Opens (Fiber f p)))
  intro x y eq
  apply e.injective
  apply (AddCommGrpCat.mono_iff_injective _).mp j
  exact (Sheaf.H.equiv₀_naturality (isTerminalTop (α := Opens (Fiber f p))) t x).trans
    ((congrArg (Sheaf.H.equiv₀ (trace f p C.X₂) (isTerminalTop (α := Opens (Fiber f p)))) eq).trans
      (Sheaf.H.equiv₀_naturality (isTerminalTop (α := Opens (Fiber f p))) t y).symm)

include c a b h k h₁ h₂ in
theorem start : Function.Injective (TraceTower.map u 0 p d C.f l l le_rfl) := by
  let _ := StalkRing.ring D p
  let _ := StalkRing.noetherian D b p
  let _ := finite u 0 c p a b k h₂
  have i : Function.Injective (complete u p P (TraceTower.induced u.σ p 0 C.f)) :=
    AdicCompletion.map_injective (P p) (f := TraceTower.induced u.σ p 0 C.f) (initial u p h)
  rw [← lift_coefficient u c p d a b (SupportTrace.first h k) h₁ l k h₂ C.f 0]
  exact (TraceFormal.equiv u 0 c p d a b k h₂ l).injective.comp
    (i.comp (TraceFormal.equiv u 0 c p d a b (SupportTrace.first h k) h₁ l).symm.injective)
end Oka.Grauert.TraceLong
