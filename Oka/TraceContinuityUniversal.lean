module

public import Oka.TraceContinuityComponents

/-! Evaluation on genuine classes describes every linear morphism of compatible systems. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceContinuity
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
variable (hf : ProperSupport f M) (hM : Coherent R M)
variable {P Q : Ideals S} (l : Local P)
variable (hn : ProperSupport f N) (hN : Coherent R N)
variable {F : SheafOfModules.{0} R} (hk : ProperSupport f F) (hF : Coherent R F)
variable {r s : ℕ}
variable (t : Local Q)
variable (j : Refines D p P Q)
variable (v : H u.σ p M q →ₗ[StalkRing.stalk S p] threads u r p d N t)

def prolong :
    threads u q p d M l →ₗ[StalkRing.stalk S p] threads u r p d N t where
  toFun x := ⟨fun n => component u q c p d a b hf hM l t j v n x,
    fun {_ _} e => DFunLike.congr_fun (commute u q c p d a b hf hM l t j v e) x⟩
  map_add' x y := Subtype.ext (funext fun n => map_add (component u q c p d a b hf hM l t j v n) x y)
  map_smul' z x := Subtype.ext (funext fun n => map_smul (component u q c p d a b hf hM l t j v n) z x)

theorem prolong_into (x : H u.σ p M q) :
    prolong u q c p d a b hf hM l t j v (into u q p d M l x) = v x :=
  TraceTower.ext u r p d N t (fun n => component_into u q c p d a b hf hM l t j v n x)

include c a b hf hM j
theorem universal :
    ∃! w : threads u q p d M l →ₗ[StalkRing.stalk S p] threads u r p d N t,
      ∀ x, w (into u q p d M l x) = v x :=
  ⟨prolong u q c p d a b hf hM l t j v,prolong_into u q c p d a b hf hM l t j v,
    fun w e => unique u q c p d a b hf hM l t j w _
      (fun x => (e x).trans (prolong_into u q c p d a b hf hM l t j v x).symm)⟩

theorem hom_bijective (N : SheafOfModules.{0} R) (r : ℕ) :
    Function.Bijective (fun w : threads u q p d M l →ₗ[StalkRing.stalk S p] threads u r p d N t =>
      w.comp (into u q p d M l)) := by
  refine ⟨fun w z e => unique u q c p d a b hf hM l t j w z (fun x => DFunLike.congr_fun e x),?_⟩
  intro v
  exact ⟨prolong u q c p d a b hf hM l t j v,
    LinearMap.ext (prolong_into u q c p d a b hf hM l t j v)⟩
end Oka.Grauert.TraceContinuity
