module

public import Oka.ClosedQuotientRows

/-! Relations among sections of quotient modules can be solved upstairs from relations among the same sections downstairs. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ClosedQuotient
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing Restriction Stein.Thickening
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (F : ∀ y : Y, Ideal (stalk S y))
variable {U V W : Opens Y} {y : Y} {E : Set Y}
variable {P Q L : Opens E} {p : E} {I J : Type}
variable {M N : SheafOfModules.{0} (sheaf D F E)}

variable [Fintype I]

def downstairs (s : I → Sec M P) (k : Restriction.cut E U ≤ P) (t : I) :
    Sec (push (projection D F E) M) U :=
  (upstairs (projection D F E) M U).symm (rst M k (s t))

theorem equation (s : I → Sec M P) (k : Restriction.cut E U ≤ P) (j : V ≤ U) (a : I → Coeff S V) :
    Equation (push (projection D F E) M) (downstairs D F s k) j a ↔
      Equation M s ((cut_le E j).trans k) (fun t => project D F E V (a t)) := by
  rw [equation_push]
  simp only [downstairs,AddEquiv.apply_symm_apply,Equation,rst_rst]
  rfl

theorem solve (g : Coherent S (push (projection D F E) M)) (s : I → Sec M P) (hp : p ∈ P) :
    Solved (sheaf D F E) P p I (fun i => Equation M s i) := by
  obtain ⟨U,rfl⟩ := ambient P
  obtain ⟨V,j,hv,J,fJ,t,k,e⟩ :=
    solved _ U g (downstairs D F s (U := U) le_rfl) p.val hp
  refine ⟨Restriction.cut E V,cut_le E j,hv,J,fJ,fun l r => project D F E V (t l r),
    fun l => (equation D F s le_rfl j _).mp (k l),?_⟩
  intro Q i a ha x hx
  obtain ⟨W,r,hw,m,w,hm⟩ := row D F a hx (show x.val ∈ V from i hx)
  have hq : Equation (push (projection D F E) M)
      (downstairs D F s (U := U) le_rfl) (r.trans j) w := by
    apply (equation D F s le_rfl (r.trans j) _).mpr
    simp only [hm]
    exact ha.restrict M m
  obtain ⟨Z,d,hz,c,b⟩ := e W r w hq x.val hw
  refine ⟨Restriction.cut E Z,(cut_le E d).trans m,hz,fun l => project D F E Z (c l),fun u => ?_⟩
  have z := congrArg (project D F E Z) (b u)
  simp only [map_sum,map_mul,project_res,hm,Transfer.rr] at z
  exact z

omit [Fintype I] in
theorem coherent_of_direct (g : Coherent S (push (projection D F E) M)) :
    Coherent (sheaf D F E) M := by
  refine ⟨finite_of_direct D F g.1,?_⟩
  intro P n φ
  apply kernel_of_solved
  intro p hp
  exact solve D F g _ hp
end Oka.Grauert.ClosedQuotient
