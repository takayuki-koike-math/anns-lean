module

public import Oka.FibreStalkAction

/-! The finite direct image splits over a fibre linearly over the base local ring. -/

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

/-- Base-stalk linear version of the finite-fibre equivalence. -/
def linear [T2Space X] (h : FiniteOver f) (p : Y) :
    let _ := structureAt c (push σ M) p
    let _ := productModule σ d M p
    G c (push σ M) p ≃ₗ[StalkRing.stalk S p] (∀ x : Fiber f p, G d M x.val) := by
  let _ := structureAt c (push σ M) p
  let _ := productModule σ d M p
  exact {
    toAddEquiv := (equivalence σ c d M hd h p).toAddEquiv
    map_smul' := fun a z => funext fun x => toFibre_act σ c d M hd p x a z }

theorem linear_apply [T2Space X] (h : FiniteOver f) (p : Y) (z : G c (push σ M) p) :
    linear σ c d M hd h p z = toFibre σ c d M hd p z := rfl

def linearVia (p : Y) {F H : SheafOfModules.{0} S} (e : F ≅ H) :
    let _ := structureAt c F p
    let _ := structureAt c H p
    G c F p ≃ₗ[StalkRing.stalk S p] G c H p := by
  let _ := structureAt c F p
  let _ := structureAt c H p
  exact {
    toAddEquiv := (via c p e).toAddEquiv
    map_smul' := fun a z => act_natural c p e.hom a z }

theorem linear_natural [T2Space X] (h : FiniteOver f) (u : M ⟶ N) (p : Y)
    (v : G c (push σ M) p) (x : Fiber f p) :
    linear σ c d N hd h p (morph c p ((direct σ).map u) v) x =
      morph d x.val u (linear σ c d M hd h p v x) :=
  natural σ c d M hd u p v x
end Oka.Grauert.FibreStalk
