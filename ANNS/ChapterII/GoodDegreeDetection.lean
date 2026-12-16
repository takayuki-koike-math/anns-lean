module

public import ANNS.ChapterII.GoodDegreePairing
public import ANNS.ChapterI.HurewiczArc

/-! # ANNS II.3.85. Ordinary degree one classes are detected on loops, component by component -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Simplicial

namespace ANNS.ChapterII.OrderedCech.TopologicalComparison.DegreeOne

open Comparison ANNS.Integral ANNS.SmallSingular
open ANNS.Integral.SmallSingular

universe u

variable {X : TopCat.{u}} {ι : Type u} {U : ι → Opens X}
    {G : Type u} [AddCommGroup G]

open ANNS.AlgebraicTopology unitInterval

theorem eval_diff (c : SingularCycles X G)
    (h : ∀ x : X, ∀ p : Path x x, c.val (pathSimplex p) = 0)
    {u v x y : X} (p : Path u x) (q : Path v y) (γ : Path x y) (e : u = v) :
    c.val (pathSimplex γ) = c.val (pathSimplex q) - c.val (pathSimplex p) := by
  subst v
  have E := h u ((p.trans γ).trans q.symm)
  rw [← reduced_path,Hurewicz.edge_trans,Hurewicz.edge_trans,Hurewicz.edge_symm,
    map_add,map_add,map_neg,reduced_path,reduced_path,reduced_path,← sub_eq_add_neg] at E
  rw [← sub_eq_zero.mp E,add_sub_cancel_left]

theorem of_loops_zero (z : ANNS.AlgebraicTopology.SingularCohomology X G 1)
    (h : ∀ x : X, ∀ p : Path x x, loopValue p G z = 0) : z = 0 := by
  obtain ⟨c,rfl⟩ := representative z
  choose root hr using (ZerothHomotopy.mk_surjective (X := X))
  have j (x : X) : Joined (root (ZerothHomotopy.mk x)) x :=
    Quotient.exact (hr (ZerothHomotopy.mk x))
  let p := fun x ↦ (j x).somePath
  let b : ANNS.Integral.SimplicialCochains.Cochain (singular X) G 0 :=
    fun s ↦ c.val (pathSimplex (p (TopCat.toSSetObj₀Equiv s)))
  have hc (x : X) (q : Path x x) : c.val (pathSimplex q) = 0 :=
    (loopValue_class q G c).symm.trans (h x q)
  have hb : ANNS.Integral.SimplicialCochains.differential (singular X) G 0 b = c.val := by
    funext s
    rw [← Hurewicz.pathSimplex_arc s,ANNS.Integral.SimplicialCochains.differential_apply,
      Fin.sum_univ_two,pathSimplex_target,pathSimplex_source]
    simp only [b,Fin.val_zero,Fin.val_one,pow_zero,pow_one,one_smul,neg_one_smul,
      ← sub_eq_add_neg]
    exact (eval_diff c hc (p _) (p _) (Hurewicz.arc s)
      (congrArg root (ZerothHomotopy.sound (Hurewicz.arc s)))).symm
  unfold singularClass
  rw [LinearEquiv.map_eq_zero_iff,Submodule.Quotient.mk_eq_zero]
  exact ⟨b,Subtype.ext hb⟩

theorem loopValue_ext {z w : ANNS.AlgebraicTopology.SingularCohomology X G 1}
    (h : ∀ x : X, ∀ p : Path x x, loopValue p G z = loopValue p G w) : z = w := by
  apply sub_eq_zero.mp
  exact of_loops_zero _ (fun x p ↦ (map_sub _ _ _).trans (sub_eq_zero.mpr (h x p)))

end ANNS.ChapterII.OrderedCech.TopologicalComparison.DegreeOne
