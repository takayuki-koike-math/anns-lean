module

public import Oka.TraceRadicalPoint
public import Oka.FlatConeCorrection

/-! On a stalk the submodule defined by the pulled ideal is the submodule of multiples over the base ring. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceReduction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase IdealFamily RegularSequence StalkModule StalkRing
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
variable {P Q : Ideals S} {I : Type} {U : Opens Y}
variable (d : ℂ →+* Coeff R ⊤) {v : M ⟶ N}
variable {C C' : ShortComplex (SheafOfModules.{0} R)} (h : C.ShortExact) (l : Local P) (x : X)

abbrev base (M : SheafOfModules.{0} R) : Module (stalk S (f x)) (G d M x) :=
  let _ := structureAt d M x
  Module.compHom (G d M x) (pullAt u x)

def atBase (v : M ⟶ N) :
    let _ := base u d x M
    let _ := base u d x N
    G d M x →ₗ[stalk S (f x)] G d N x :=
  let _ := base u d x M
  let _ := base u d x N
  { toFun := morph d x v
    map_add' := map_add _
    map_smul' := fun z => act_natural d x v (pullAt u x z) }

theorem mem (P : Ideals S) (y : G d M x) :
    let _ := base u d x M
    y ∈ part d (IdealFamily.pulled u P) M x ↔
      y ∈ P (f x) • (⊤ : Submodule (stalk S (f x)) (G d M x)) := by
  let _ := StalkRing.ring D (f x)
  let _ := StalkRing.ring T x
  let _ := (pullAt u x).toAlgebra
  let _ := structureAt d M x
  let _ := base u d x M
  let _ := IsScalarTower.of_compHom (stalk S (f x)) (stalk R x) (G d M x)
  have s := Ideal.smul_restrictScalars (P (f x)) (⊤ : Submodule (stalk R x) (G d M x))
  rw [Submodule.restrictScalars_top] at s
  exact Iff.of_eq (congrArg (fun L => y ∈ L) s)
end Oka.Grauert.TraceReduction
