module

public import Oka.FibreStalkSupport
public import Oka.TraceTensorAction

/-! Compatibility of the finite-fibre decomposition with the actions of the analytic local rings. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FibreStalk
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf ComplexStalk StalkModule
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y} {f : TopCat.of X ⟶ TopCat.of Y} {p : Y}
variable (σ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
  (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)
variable (c : ℂ →+* Coeff S ⊤) (d : ℂ →+* Coeff R ⊤)
variable (M : SheafOfModules.{0} R) {N : SheafOfModules.{0} R}
variable (hd : (pull σ ⊤).comp c = d)

theorem toFibre_act (p : Y) (x : Fiber f p) (a : StalkRing.stalk S p)
    (z : G c (push σ M) p) :
    toFibre σ c d M hd p (act a z) x =
      act (TraceTensor.alongHom σ p x a) (toFibre σ c d M hd p z x) := by
  obtain ⟨U,hp,r,s,rfl,rfl⟩ := representatives a z
  rw [act_germ,germ_formula,TraceTensor.along_germ,germ_formula,act_germ]
  rfl

abbrev alongModule (p : Y) (x : Fiber f p) : Module (StalkRing.stalk S p) (G d M x.val) :=
  let _ := structureAt d M x.val
  Module.compHom (G d M x.val) (TraceTensor.alongHom σ p x)

abbrev productModule (p : Y) :
    Module (StalkRing.stalk S p) (∀ x : Fiber f p, G d M x.val) :=
  let _ : ∀ x : Fiber f p, Module (StalkRing.stalk S p) (G d M x.val) := alongModule σ d M p
  inferInstance
end Oka.Grauert.FibreStalk
