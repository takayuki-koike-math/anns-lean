module

public import Oka.RingedBackCriteria
public import Oka.GodementEmbedding

/-! Sheaf maps into a direct image are detected by the semilinear maps at points upstairs. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Ringed
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk StalkModule
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y} {U V W : Opens Y}
variable (σ : Arrow R S f)
variable (c : ℂ →+* Coeff S ⊤) (d : ℂ →+* Coeff R ⊤) (x : X)
variable {M M' : SheafOfModules.{0} S} {N N' : SheafOfModules.{0} R}
variable (v : M ⟶ push σ N)

include c d in
theorem stalk_ext (w : M ⟶ push σ N)
    (h : ∀ x, ∀ z : G c M (f x), stalkMap σ c d x v z = stalkMap σ c d x w z) : v = w := by
  ext U s
  apply (upstairs σ N U.unop).injective
  apply Godement.injective d N
  apply (Godement.sections d N (pre f U.unop)).injective
  funext y
  let x := y.val
  have hx : x ∈ pre f U.unop := y.property
  have j := h x (germ c M (show f x ∈ U.unop from hx) s)
  rw [on_germ,on_germ] at j
  exact j
end Oka.Grauert.Ringed
