module

public import Oka.RingedBackEquiv
public import Oka.PrincipalDerivedEpi

/-! Support of the actual inverse image of a sheaf of modules. Surjectivity of the tensor comparison at stalks suffices. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Ringed
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk StalkModule Stein.Thickening LocalRank
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y} {U V W : Opens Y}
variable (σ : Arrow R S f)
variable (c : ℂ →+* Coeff S ⊤) (d : ℂ →+* Coeff R ⊤) (x : X)
variable {M M' : SheafOfModules.{0} S} {N N' : SheafOfModules.{0} R}
variable (v : M ⟶ push σ N)
variable {A : Functions X} {B : Functions Y}
variable (T : Thickening R A) (D : Thickening S B)
open StalkRing
open scoped TensorProduct
variable {I J : Type} [Fintype I] [Fintype J]
variable {s : I → Sec M U} {i : V ≤ U} {t : J → Row S I V}

include c d v T D σ in
theorem tensor_support (t : ∀ x, Function.Surjective (IdealOver.tensor σ c d x v T D)) :
    moduleSupport N ⊆ f ⁻¹' moduleSupport M := by
  intro x hx
  by_contra h
  apply hx
  refine ⟨pre f (offSupport M),h,?_⟩
  intro U i s
  have vanish (y : U) : ComplexStalk.germ d N y.property s = 0 := by
    let _ := ring D (f y.val)
    let _ := ring T y.val
    let _ := (Ringed.scalar σ y.val).toAlgebra
    let _ := structureAt c M (f y.val)
    let _ := structureAt d N y.val
    have : Subsingleton (G c M (f y.val)) := Principal.off_stalk c (f y.val) (i y.property)
    obtain ⟨a,ha⟩ := t y.val (ComplexStalk.germ d N y.property s)
    rw [← ha,Subsingleton.elim a 0,map_zero]
  choose V hV j hj using fun y : U => ComplexStalk.vanishes (vanish y)
  exact local_eq N j (fun z hz => ⟨⟨z,hz⟩,hV ⟨z,hz⟩⟩) s 0
    (fun y => by rw [hj,rst_zero])

include c d T D in
theorem back_support (M : SheafOfModules.{0} S) :
    moduleSupport ((back σ).obj M) ⊆ f ⁻¹' moduleSupport M :=
  tensor_support σ c d (unit σ M) T D (fun x => (unit_tensor σ c d x M T D).2)
end Oka.Grauert.Ringed
