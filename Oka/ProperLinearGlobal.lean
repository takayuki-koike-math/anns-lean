module

public import Oka.ProperLinearMaps

/-! The stalk action extends actual multiplication by pulled-back global functions. Comparison over the complex numbers. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ProperBase
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk StalkModule Parameter Serre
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
variable [T2Space X] (h : ProperAt f p)

open scoped ClosedSupport

abbrev upstairsModule (f : TopCat.of X ⟶ TopCat.of Y) (p : Y)
    (M : SheafOfModules.{0} R) (q : ℕ) : Module (Coeff R ⊤) (target f p M q) :=
  ClosedSupport.scalarAction (ClosedSupport.inverseImage (CompactTrace.incl (Fiber f p))) M q

omit [T2Space X] in
theorem right_times (T : Thickening R A) (z : Coeff R ⊤) (x : target f p M q) :
    let _ := upstairsModule f p M q
    rightMap f p (Parameter.times T M z) q x = z • x := by
  let _ := upstairsModule f p M q
  have r : (SheafOfModules.toSheaf R).map (Parameter.times T M z) = mult M z := by
    ext U s
    rfl
  unfold rightMap traceMap
  rw [r]
  rfl

variable (M)

theorem global_smul (z : Coeff S ⊤) (x : target f p M q) :
    let _ := atModule u.σ c p M h q
    let _ := upstairsModule f p M q
    StalkRing.global S p z • x = (show Coeff R ⊤ from pull u.σ ⊤ z) • x := by
  let _ := atModule u.σ c p M h q
  let _ := upstairsModule f p M q
  obtain ⟨y,rfl⟩ := (equiv u.σ c p M h q).surjective x
  refine (at_eq u.σ c p M h q (StalkRing.global S p z) y).symm.trans ?_
  refine (congrArg (equiv u.σ c p M h q) (global_act c _ p D z y)).trans ?_
  refine (congrArg (fun v => equiv u.σ c p M h q (morph c p v y))
    (derived_times u M z q).symm).trans ?_
  exact (ProperBase.natural u.σ c p h (times T M (pull u.σ ⊤ z)) q y).trans
    (right_times q p T (pull u.σ ⊤ z) _)

abbrev complex (u : Layers.Lift T D g) (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
    (M : SheafOfModules.{0} R) : Module ℂ (target f p M q) :=
  ClosedSupport.complex (CompactTrace.incl (Fiber f p)) ((pull u.σ ⊤).comp c) M q

theorem constants_smul (a : ℂ) (x : target f p M q) :
    let _ := atModule u.σ c p M h q
    let _ := complex u q c p M
    StalkModule.constants c p a • x = a • x :=
  global_smul u M q c p h (c a) x

def linear :
    let _ := complex u q c p M
    source u.σ c p M q ≃ₗ[ℂ] target f p M q := by
  let _ := complex u q c p M
  let _ := atModule u.σ c p M h q
  refine (equiv u.σ c p M h q).toLinearEquiv ?_
  intro a x
  exact (congrArg (equiv u.σ c p M h q) (constant_action c (im u.σ M q) p a x).symm).trans
    ((at_eq u.σ c p M h q (StalkModule.constants c p a) x).trans (constants_smul u M q c p h a _))
end Oka.Grauert.ProperBase
