module

public import Oka.RestrictionTarget

/-! Descent of the semilinear map through the quotient by the vanishing ideal. The induced map intertwines scalar multiplication over the subspace. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Restriction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule AnalyticSets LocalRank Components
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {M N : SheafOfModules.{0} S} {E : Set Y}
variable {U V W : Opens Y} {P Q L : Opens E} {p : E} {I : Type}
variable {K : SheafOfModules.{0} (B.induced E).R} (w : M ⟶ push (map D E) K)

def descend (p : E) :
    let _ := structureAt c M p.val
    let _ := structureAt (inducedScalars D c E) K p
    Value D c M p →ₛₗ[toStalk D p] target D c (K := K) p := by
  let _ := structureAt c M p.val
  let _ := structureAt (inducedScalars D c E) K p
  refine Submodule.liftQ _ (semilinear D c w p) ?_
  intro x h
  rw [LinearMap.mem_ker]
  refine Submodule.smul_induction_on h ?_ ?_
  · intro a ha y _
    have z : toStalk D p a = 0 := (kernel_eq D p).ge ha
    rw [map_smulₛₗ,z,zero_smul]
  · intro x y hx hy
    rw [map_add,hx,hy,zero_add]

theorem descend_germ (hp : p.val ∈ U) (s : Sec M U) :
    descend D c w p (atPoint D c (p := p) hp s) =
      ComplexStalk.germ (inducedScalars D c E) K (show p ∈ cut E U from hp)
        (applySection D w s) :=
  evaluate_germ D c w hp s

theorem descend_smul (p : E) (r : stalk (B.induced E).R p) (v : Value D c M p) :
    descend D c w p (liftGerm D p r • v) = act r (descend D c w p v) := by
  let _ := StalkRing.ring D p.val
  let _ := structureAt c M p.val
  let _ := structureAt (inducedScalars D c E) K p
  obtain ⟨a,rfl⟩ := onto D p r
  have e : liftGerm D p (toStalk D p a) = Ideal.Quotient.mk (along D E p.val) a :=
    (iso D p).symm_apply_eq.mpr (iso_mk D p _).symm
  rw [e]
  exact map_smulₛₗ (descend D c w p) a v
end Oka.Grauert.Restriction
