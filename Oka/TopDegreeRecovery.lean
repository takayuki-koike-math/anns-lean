module

public import Oka.TopDegreeThickKernel

/-! Exact criterion for recovering global cohomology from a family of finite analytic neighbourhoods. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.TopDegree
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 67000
open Transfer Stein AnalyticSheaf AnalyticSpace ComplexStalk StalkRing
variable {W X Y Z : AnalyticSpace} {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {L M P : SheafOfModules.{0} X.R} {N A B : SheafOfModules.{0} Y.R} {q : ℕ}

open AnalyticDimension
variable {n d : ℕ} {y : Y} {E : Set Y}
variable (S : IsStein Y.A) (h : ProperSupport f.base M) (m : Coherent X.R M)
variable (t : Remmert.Isolated E)
variable (b : ∀ y ∈ E, Bounded X.A (moduleSupport M ∩ Fiber f.base y) q)
variable (r : E → ℕ)

include S h m t b

theorem support_of_injective (a : Function.Injective (toThick f M q r)) :
    moduleSupport ((image f q).obj M) ⊆ E := by
  intro y hy
  by_contra e
  have z : Subsingleton (Cohomology.residue f M q y) := by
    suffices w : ∀ v : Cohomology.residue f M q y, v = 0 from
      ⟨fun v u => (w v).trans (w u).symm⟩
    intro v
    obtain ⟨u,rfl⟩ := (LocalRank.multiples Y.T Y.scalars ((image f q).obj M) y).mkQ_surjective v
    obtain ⟨x,d,g⟩ := outside S h m t b r e u
    have hx := a (d.trans (map_zero _).symm)
    rw [hx,map_zero,map_zero] at g
    exact g.symm
  exact ((LocalRank.size_zero Y.T Y.scalars _ y Y.atlas (RingHom.ext Y.reduce_constant)
    (on_support f h m q).1).mp Module.finrank_zero_of_subsingleton) hy

theorem injective_iff (i : moduleSupport ((image f q).obj M) ⊆ E) :
    Function.Injective (toThick f M q r) ↔
      ∀ y : E, LocalRank.powers Y.T Y.scalars ((image f q).obj M) y.val (r y+1) = ⊥ := by
  let e := productEquiv S h m i t
  have ev (x : ↥(Cohomology.H X M q)) (y : E) : toStalk f M q y.val x = e x y := rfl
  rw [injective_iff_map_eq_zero]
  constructor
  · intro a y
    apply le_bot_iff.mp
    intro v hv
    let w : ∀ z : E, G Y.scalars ((image f q).obj M) z.val := Pi.single y v
    obtain ⟨x,hx⟩ := e.surjective w
    have k : toThick f M q r x = 0 := by
      apply (thick_zero h m b r x).mpr
      intro z
      rw [ev,hx]
      by_cases hzy : z = y
      · subst z
        rw [show w y = v by simp only [w,Pi.single_eq_same]]
        exact hv
      · rw [show w z = 0 by simp only [w,Pi.single_eq_of_ne hzy]]
        exact Submodule.zero_mem _
    change v = 0
    exact (show w y = v by simp only [w,Pi.single_eq_same]).symm.trans
      ((congrFun hx.symm y).trans (by rw [a x k,map_zero]; rfl))
  · intro l x hx
    apply e.injective
    rw [map_zero]
    funext y
    have u := (thick_zero h m b r x).mp hx y
    rw [ev,l] at u
    exact u
end Oka.Grauert.AnalyticSpace.TopDegree
