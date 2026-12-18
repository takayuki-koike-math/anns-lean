module

public import Oka.FlatRowScalar

/-! Writing exactness in coordinates for any evaluation on which the scalar maps are multiplication. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Perfect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Stein.Thickening SiteSections ComplexStalk StalkRing StalkModule Cartan Cech Parameter Adic RegularSequence
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable {I : Type} {Ω : I → Opens X} {l : List I} {O V W : Opens Y} {p : Y} {n q : ℕ}
variable (c : ℂ →+* Coeff S ⊤)
variable (d : ℂ →+* Coeff R ⊤) {L : SheafOfModules.{0} R} {x : X} {m : ℕ}

def Equational {A : Type} [CommRing A] (E : Type) [AddCommGroup E] [Module A E]
    (b : Fin n → A) (a : Fin m → Fin n → A) : Prop :=
  ∀ x : Fin n → E, (∑ i, b i • x i = 0) ↔
    ∃ y : Fin m → E, ∀ i, x i = ∑ j, a j i • y j

theorem Values.equations (F : Values R) {A' : Type} [CommRing A']
    [Module A' (F.space M)] (v : Coeff S ⊤ →+* A')
    (h : ∀ z x, F.map (scalarMap u M z) x = v z • x)
    (a : Fin m → Fin n → Coeff S ⊤) (b : Fin n → Coeff S ⊤) :
    Function.Exact (F.map (columnMap u M a)) (F.map (rowMap u M b)) ↔
      Equational (F.space M) (v ∘ b) (fun j => v ∘ a j) := by
  rw [F.relations u]
  simp only [h,Equational,Function.comp_apply]

theorem at_source (x : X) (a : Fin m → Fin n → Coeff S ⊤) (b : Fin n → Coeff S ⊤) :
    let _ := StalkRing.ring D (f x)
    let _ := structureAt d M x
    let _ := Module.compHom (G d M x) (pullAt u x)
    Function.Exact (morph d x (columnMap u M a)) (morph d x (rowMap u M b)) ↔
      Equational (G d M x) (StalkRing.global S (f x) ∘ b)
        (fun j => StalkRing.global S (f x) ∘ a j) := by
  let _ := StalkRing.ring D (f x)
  let _ := structureAt d M x
  let _ : Module (stalk S (f x)) ((fibreValues d x).space M) :=
    Module.compHom (G d M x) (pullAt u x)
  refine (fibreValues d x).equations u (StalkRing.global S (f x)) ?_ a b
  intro z y
  change _ = StalkModule.act (pullAt u x (StalkRing.global S (f x) z)) y
  rw [pullAt_global,global_act d M x T]
  rfl

theorem at_term (Ω : I → Opens X) (l : List I) (p : Y) (j : ℕ)
    (a : Fin m → Fin n → Coeff S ⊤) (b : Fin n → Coeff S ⊤) :
    let _ := StalkRing.ring D p
    let _ := structureAt c (term u Ω l M j) p
    Function.Exact (push u c Ω l p (columnMap u M a) j) (push u c Ω l p (rowMap u M b) j) ↔
      Equational (G c (term u Ω l M j) p) (StalkRing.global S p ∘ b)
        (fun k => StalkRing.global S p ∘ a k) := by
  let _ := StalkRing.ring D p
  let _ : Module (stalk S p) ((termValues u Ω l p c j).space M) := structureAt c (term u Ω l M j) p
  exact (termValues u Ω l p c j).equations (M := M) u (StalkRing.global S p)
    (fun z y => scalar_push (M := M) u c Ω l p z j y) a b
end Oka.Grauert.Perfect
