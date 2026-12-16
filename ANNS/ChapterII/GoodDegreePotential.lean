module

public import ANNS.ChapterII.GoodDegreeTotal
public import ANNS.ChapterII.GoodDegreePaths

/-! # ANNS II.3.85. A common potential for chart and path differences -/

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

abbrev Potential (U : ι → Opens X) (G : Type u) [AddCommGroup G] :=
  ANNS.Integral.CechSimplicial.Cochain (complexes U) G 0 0

def atVertex (b : Potential U G) (i : ι) (x : X) : G :=
  ANNS.Integral.CechSimplicial.value (complexes U) G b (fun _ : Fin 1 ↦ i) (TopCat.toSSetObj₀Equiv.symm x)

theorem chart_difference (b : Potential U G) (a : NerveCycles U G)
    (h : ANNS.Integral.CechSimplicial.coboundary (complexes U) G 0 0 b =
      ANNS.Integral.SmallSingular.constantCochain X (sets U) G 1 a.val)
    (i j : ι) (x : X) (hi : x ∈ U i) (hj : x ∈ U j) :
    atVertex b j x - atVertex b i x =
      a.val ⟨![i,j],x,by intro k; fin_cases k; exact hi; exact hj⟩ := by
  let s : (singular X) _⦋0⦌ := TopCat.toSSetObj₀Equiv.symm x
  have hs : s ∈ (ANNS.Integral.CechSimplicial.intersection (complexes U) ![i,j]).obj _ := by
    apply (ANNS.Integral.CechSimplicial.mem_intersection_iff _ _ _).mpr
    intro k
    apply (mem_inSubset_iff _ _ _ _).mpr
    intro z
    fin_cases k
    · exact hi
    · exact hj
  have e := ANNS.Integral.CechSimplicial.coboundary_value (complexes U) G 0 0 b ![i,j] s hs
  rw [h,ANNS.Integral.CechSimplicial.value_of_mem _ _ _ _ _ hs,Fin.sum_univ_two] at e
  simp only [Fin.val_zero,Fin.val_one,pow_zero,pow_one,one_smul,neg_one_smul] at e
  have f : ![i,j] ∘ (0 : Fin 2).succAbove = fun _ ↦ j := by funext k; fin_cases k; rfl
  have g : ![i,j] ∘ (1 : Fin 2).succAbove = fun _ ↦ i := by funext k; fin_cases k; rfl
  rw [f,g,← sub_eq_add_neg] at e
  exact e.symm

theorem path_difference (b : Potential U G) (c : SingularCycles X G)
    (h : ANNS.Integral.CechSimplicial.differential (complexes U) G 0 0 b =
      - ANNS.Integral.CechSimplicial.augmentation (complexes U) G 1
        (ANNS.Integral.SimplicialCochains.pullback G (cover X (sets U)).ι 1 c.val))
    (i : ι) {x y : X} (p : Path x y) (hp : Set.range p ⊆ U i) :
    c.val (pathSimplex p) = atVertex b i x - atVertex b i y := by
  let t := fun _ : Fin 1 ↦ i
  let S := ANNS.Integral.CechSimplicial.intersection (complexes U) t
  let z : (S : SSet) _⦋1⦌ := ⟨pathSimplex p,
    (ANNS.Integral.CechSimplicial.mem_intersection_iff _ _ _).mpr (fun _ ↦ pathSimplex_in p hp)⟩
  have e := congrFun (congrFun h t) z
  rw [ANNS.Integral.CechSimplicial.differential_apply,ANNS.Integral.SimplicialCochains.differential_apply,
    Fin.sum_univ_two] at e
  simp only [Fin.val_zero,Fin.val_one,pow_zero,pow_one,one_smul,neg_one_smul,
    ← sub_eq_add_neg] at e
  let v := ANNS.Integral.CechSimplicial.value (complexes U) G b t
  have hv (k : Fin 2) : b t ((S : SSet).δ k z) = v ((singular X).δ k (pathSimplex p)) :=
    (ANNS.Integral.CechSimplicial.value_of_mem _ _ _ _ _ ((S : SSet).δ k z).property).symm
  change b t ((S : SSet).δ 0 z) - b t ((S : SSet).δ 1 z) = - c.val (pathSimplex p) at e
  rw [hv,hv,pathSimplex_target,pathSimplex_source] at e
  exact neg_injective (e.symm.trans (neg_sub _ _).symm)

end ANNS.ChapterII.OrderedCech.TopologicalComparison.DegreeOne
