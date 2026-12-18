module

public import Oka.TraceGermLaws

/-! Fibre cohomology over the base stalk via sections on neighbourhoods, independent of any comparison isomorphism. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceGerm
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y} {f : TopCat.of X ⟶ TopCat.of Y}
variable (σ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
  (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)
variable (p : Y)
variable (M : SheafOfModules.{0} R) {N : SheafOfModules.{0} R}
variable (q : ℕ)

abbrev moduleAt : Module (StalkRing.stalk S p) (target f p M q) where
  smul z x := Sheaf.H.map (scalar σ p M z) q x
  one_smul x := by
    change Sheaf.H.map (scalar σ p M 1) q x = _
    rw [scalar_one,Sheaf.H.map_id_apply]
  mul_smul a b x := by
    change Sheaf.H.map (scalar σ p M (a*b)) q x = _
    rw [scalar_mul,Sheaf.H.map_comp_apply]
    rfl
  smul_zero a := map_zero (Sheaf.H.map (scalar σ p M a) q)
  smul_add a x y := map_add (Sheaf.H.map (scalar σ p M a) q) x y
  add_smul a b x := by
    change Sheaf.H.map (scalar σ p M (a+b)) q x = _
    rw [scalar_add,Sheaf.H.map_add_apply]
    rfl
  zero_smul x := by
    have e := Sheaf.H.map_add_apply (scalar σ p M 0) (scalar σ p M 0) x
    rw [← scalar_add,add_zero] at e
    exact add_eq_left.mp e.symm

theorem germ_smul (hu : p ∈ U) (a : Coeff S U) (x : target f p M q) :
    let _ := moduleAt σ p M q
    StalkRing.germ S hu a • x =
      TraceScalar.endomorphism M (contained p f hu) (pull σ U a) q x :=
  congrArg (fun v => Sheaf.H.map v q x) (scalar_germ σ p M hu a)

variable {M}

theorem map_smul (v : M ⟶ N) (z : StalkRing.stalk S p) (x : target f p M q) :
    let _ := moduleAt σ p M q
    let _ := moduleAt σ p N q
    rightMap f p v q (z • x) = z • rightMap f p v q x := by
  change Sheaf.H.map (traceMap f p v) q (Sheaf.H.map (scalar σ p M z) q x) =
    Sheaf.H.map (scalar σ p N z) q (Sheaf.H.map (traceMap f p v) q x)
  rw [← Sheaf.H.map_comp_apply,← Sheaf.H.map_comp_apply,scalar_natural]

def map (v : M ⟶ N) :
    let _ := moduleAt σ p M q
    let _ := moduleAt σ p N q
    target f p M q →ₗ[StalkRing.stalk S p] target f p N q := by
  let _ := moduleAt σ p M q
  let _ := moduleAt σ p N q
  exact { rightMap f p v q with map_smul' := map_smul σ p q v }
end Oka.Grauert.TraceGerm
