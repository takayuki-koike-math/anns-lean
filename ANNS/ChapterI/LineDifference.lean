module

public import ANNS.ChapterI.LineCommon

/-! # Integer changes on possibly disconnected overlaps as actual edge boundaries
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open Set Function Topology Filter
open scoped Classical

namespace ANNS.LineClass

open CategoryTheory Integral Integral.CechSimplicial ANNS.SmallSingular
open scoped Simplicial
universe u
variable {X κ ι : Type u} [TopologicalSpace X] {W : κ → Set X} {U : ι → Set X}
variable {τ : Type u} {P : Good X ι} {Q : Good X τ} {l : Refine W P.U} {r : Refine W Q.U}
variable {n : Cycles P} {n' : Cycles Q}
namespace Difference
variable (d : Difference l r n n')

def integerPart (z : ℂ) : ℤ := if h : Exp z = 1 then ((exp_one_iff _).mp h).choose else 0

theorem integerPart_eq {z : ℂ} (h : Exp z = 1) : (integerPart z : ℂ) = z := by
  rw [integerPart,dite_eq_left h]
  exact ((exp_one_iff _).mp h).choose_spec.symm

abbrev S (W : κ → Set X) {q : ℕ} (t : Fin (q+1) → κ) (p : ℕ) :=
  (intersection (sub W) t : SSet) _⦋p⦌

theorem point_mem {q p : ℕ} {t : Fin (q+1) → κ} (s : S W t p)
    (x : SimplexCategory.toTop.obj ⦋p⦌) (i : Fin (q+1)) : s.val.down.hom x ∈ W (t i) := by
  have h : intersection (sub W) t ≤ inSubset X (W (t i)) :=
    iInf_le (fun j ↦ inSubset X (W (t j))) i
  exact (mem_inSubset_iff X _ _ _).mp (h _ s.property) x

def pt (p : ℕ) : SimplexCategory.toTop.obj ⦋p⦌ := Classical.choice inferInstance

def prim : Cochain (sub W) ℤ 0 1 :=
  fun t s ↦ integerPart (d.M (t 0) (t 1) (s.val.down.hom (pt 0)))

theorem prim_closed : differential (sub W) ℤ 0 1 d.prim = 0 := by
  funext t s
  rw [differential_apply,Integral.SimplicialCochains.differential_apply,Fin.sum_univ_two]
  simp only [Fin.val_zero,Fin.val_one,pow_zero,pow_one,one_smul,neg_one_smul]
  apply sub_eq_zero.mpr
  apply congrArg integerPart
  have h : Continuous (d.M (t 0) (t 1) ∘ s.val.down.hom) :=
    (d.cont _ _).comp_continuous s.val.down.hom.continuous
      (fun x ↦ ⟨point_mem s x 0,point_mem s x 1⟩)
  let : ConnectedSpace (SimplexCategory.toTop.{u}.obj ⦋1⦌) := by
    change ConnectedSpace (ULift.{u} (Convexity.StdSimplex ℝ (Fin 2)))
    exact Homeomorph.ulift.symm.surjective.connectedSpace Homeomorph.ulift.symm.continuous
  exact integral_constant (Y := SimplexCategory.toTop.{u}.obj ⦋1⦌) h (fun x ↦ d.period_one _ _ _ (point_mem s x 0) (point_mem s x 1))
    ((SimplexCategory.toTop.map (SimplexCategory.δ 0)).hom (pt 0))
    ((SimplexCategory.toTop.map (SimplexCategory.δ 1)).hom (pt 0))

theorem res_eq (l : Refine W P.U) (n : Cycles P) (t : Fin 3 → κ) (s : S W t 0) :
    l.res 2 n.val t s = tripleAt n.val (l.f (t 0)) (l.f (t 1)) (l.f (t 2)) :=
  (tripleAt_tuple n.val (Integral.SmallSingular.tupleOfSimplex X P.U (l.f ∘ t)
    ((l.simplex t).app _ s))).symm

theorem prim_delta : coboundary (sub W) ℤ 0 1 d.prim = l.res 2 n.val - r.res 2 n'.val := by
  funext t s
  rw [coboundary_apply,Pi.sub_apply,Pi.sub_apply,res_eq l n,res_eq r n']
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,
    Finset.sum_apply,Pi.smul_apply,Fin.val_succ,Fin.val_zero,zero_add,pow_zero,one_smul,
    pow_one,neg_smul,show (-1 : ℤ)^(1+1) = 1 by decide]
  let x : X := s.val.down.hom (pt 0)
  let m := fun i j ↦ integerPart (d.M (t i) (t j) x)
  change m 1 2 + (-m 0 2 + m 0 1) = _
  have e (i j) : (m i j : ℂ) = d.M (t i) (t j) x :=
    integerPart_eq (d.period_one _ _ _ (point_mem s (pt 0) i) (point_mem s (pt 0) j))
  have h := d.delta _ _ _ x (point_mem s (pt 0) 0) (point_mem s (pt 0) 1) (point_mem s (pt 0) 2)
  rw [← e 1 2,← e 0 2,← e 0 1] at h
  rw [← add_assoc,← sub_eq_add_neg]
  exact_mod_cast h

end Difference

end ANNS.LineClass
