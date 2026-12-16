module

public import Oka.PrincipalFactorization
public import Oka.ProTower

/-! Uniform pro-vanishing of the comparison kernels and commutation for the reductions. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Principal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Horseshoe
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y} {V W U : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g)
variable {M N : SheafOfModules.{0} R} {L : SheafOfModules.{0} S}
open Cartan Parameter ComplexStalk
variable (M) (z : Coeff S ⊤) (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)


/-- The kernel of the comparison need not vanish at a fixed level. Its
image in the quotient a bounded number of levels below is always zero. -/
theorem pro_kernel {b : ℕ} (hb : Onto u M z c p b) :
    Tower.ProKernel (adicMap u M z q c p) (reductions D c (Parameter.image u M q) p z) b := by
  intro n x hx
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [adicMap_mk] at hx
  obtain ⟨y,hy⟩ := (ComplexStalk.exact c p (left u M (z^(b+n)) q).exact x).mp hx
  have e := pow_add z b n
  obtain ⟨v,hv⟩ := hb n _ (pull_factor u e) q y
  rw [reductions,Submodule.mapQ_apply,LinearMap.id_apply]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  refine ⟨morph c p (includePower u M (z^b) q) v,?_⟩
  change morph c p (includePower u M (z^(b+n)) q) y = x at hy
  change morph c p (raiseMap u M q e) v = y at hv
  rw [← hy,← hv,← ComplexStalk.comp c (raiseMap u M q e),raise_include,ComplexStalk.comp]

theorem reductions_commute :
    Tower.Commuting (reductions D c (Parameter.image u M q) p z) := by
  intro x k b n
  choose y hy using fun m => Submodule.Quotient.mk_surjective _ (x m)
  rw [← hy,← hy]
  simp only [reductions,Submodule.mapQ_apply,LinearMap.id_apply]
  rw [Nat.add_left_comm b k n]

end Oka.Grauert.Principal
