module

public import Oka.ProperLinearStalk

/-! Linearity of both cohomological maps and connecting morphisms for the local ring action. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ProperBase
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk StalkModule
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

variable {M}

theorem map_act (a : M ⟶ N) (z : StalkRing.stalk S p) (x : target f p M q) :
    let _ := atModule σ c p M h q
    let _ := atModule σ c p N h q
    rightMap f p a q (z • x) = z • rightMap f p a q x := by
  let _ := atModule σ c p M h q
  let _ := atModule σ c p N h q
  obtain ⟨y,rfl⟩ := (equiv σ c p M h q).surjective x
  refine (congrArg (rightMap f p a q) (at_eq σ c p M h q z y).symm).trans ?_
  refine (natural σ c p h a q _).symm.trans ?_
  refine (congrArg (equiv σ c p N h q)
    (act_natural c p (((direct σ).rightDerived q).map a) z y)).trans ?_
  exact (at_eq σ c p N h q z _).trans
    (congrArg (fun t : target f p N q => z • t) (natural σ c p h a q y))

variable {C : ShortComplex (SheafOfModules.{0} R)}

theorem boundary_act (e : C.ShortExact) (z : StalkRing.stalk S p) (x : target f p C.X₃ q) :
    let _ := atModule σ c p C.X₃ h q
    let _ := atModule σ c p C.X₁ h (q+1)
    fibreBoundary f p e q (z • x) = z • fibreBoundary f p e q x := by
  let _ := atModule σ c p C.X₃ h q
  let _ := atModule σ c p C.X₁ h (q+1)
  obtain ⟨y,rfl⟩ := (equiv σ c p C.X₃ h q).surjective x
  refine (congrArg (fibreBoundary f p e q) (at_eq σ c p C.X₃ h q z y).symm).trans ?_
  refine (boundary_formula σ c p e h q _).symm.trans ?_
  refine (congrArg (equiv σ c p C.X₁ h (q+1))
    (act_natural c p ((Horseshoe.longExact (direct σ) e).connecting q) z y)).trans ?_
  exact (at_eq σ c p C.X₁ h (q+1) z _).trans
    (congrArg (fun t : target f p C.X₁ (q+1) => z • t) (boundary_formula σ c p e h q y))

def mapAt (a : M ⟶ N) :
    let _ := atModule σ c p M h q
    let _ := atModule σ c p N h q
    target f p M q →ₗ[StalkRing.stalk S p] target f p N q := by
  let _ := atModule σ c p M h q
  let _ := atModule σ c p N h q
  exact { rightMap f p a q with map_smul' := map_act σ c p h q a }

def boundaryAt (e : C.ShortExact) :
    let _ := atModule σ c p C.X₃ h q
    let _ := atModule σ c p C.X₁ h (q+1)
    target f p C.X₃ q →ₗ[StalkRing.stalk S p] target f p C.X₁ (q+1) := by
  let _ := atModule σ c p C.X₃ h q
  let _ := atModule σ c p C.X₁ h (q+1)
  exact { fibreBoundary f p e q with map_smul' := boundary_act σ c p h q e }
end Oka.Grauert.ProperBase
