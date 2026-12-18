module

public import Oka.ProperBaseUnique
public import Oka.StalkModuleFinite
public import Oka.NaturalExcision

/-! The stalk action transported to fibre cohomology, and finiteness for finite-type direct images. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ProperBase
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk StalkModule Parameter Serre
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y} {f : TopCat.of X ⟶ TopCat.of Y}
variable (σ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
  (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)
variable (c : ℂ →+* Coeff S ⊤) (p : Y)
variable (M : SheafOfModules.{0} R) {N : SheafOfModules.{0} R}
variable [T2Space X] (h : ProperAt f p)
variable (q : ℕ)

abbrev atModule : Module (StalkRing.stalk S p) (target f p M q) :=
  let _ := structureAt c (im σ M q) p
  (equiv σ c p M h q).symm.module _

def atLinear :
    let _ := structureAt c (im σ M q) p
    let _ := atModule σ c p M h q
    source σ c p M q ≃ₗ[StalkRing.stalk S p] target f p M q := by
  let _ := structureAt c (im σ M q) p
  exact ((equiv σ c p M h q).symm.linearEquiv (StalkRing.stalk S p)).symm

theorem atLinear_apply (x : source σ c p M q) :
    let _ := structureAt c (im σ M q) p
    let _ := atModule σ c p M h q
    atLinear σ c p M h q x = equiv σ c p M h q x := rfl

theorem at_eq (z : StalkRing.stalk S p) (x : source σ c p M q) :
    let _ := atModule σ c p M h q
    equiv σ c p M h q (act z x) = z • equiv σ c p M h q x := by
  let _ := structureAt c (im σ M q) p
  let _ := atModule σ c p M h q
  exact map_smul (atLinear σ c p M h q) z x

theorem finite_of_image (t : (im σ M q).IsFiniteType) :
    let _ := atModule σ c p M h q
    Module.Finite (StalkRing.stalk S p) (target f p M q) := by
  let _ := structureAt c (im σ M q) p
  let _ := atModule σ c p M h q
  let _ := StalkModule.finite c (im σ M q) p t
  exact Module.Finite.equiv (atLinear σ c p M h q)
end Oka.Grauert.ProperBase
