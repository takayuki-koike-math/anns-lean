module

public import ANNS.ChapterII.SingularOneTotal
public import ANNS.ChapterII.GoodDegreeSubdivision

/-! # ANNS II.3.81, II.3.85. Path potentials and the oriented sum for every subordinate subdivision. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Simplicial

namespace ANNS.ChapterII.OrderedCech.TopologicalComparison.DegreeOne

open Comparison ANNS.Integral ANNS.SmallSingular
open ANNS.Integral.SmallSingular

universe u

variable {X : TopCat.{u}} {ι : Type u} {U : ι → Opens X}
    {G : Type u} [AddCommGroup G]

open ANNS.AlgebraicTopology unitInterval

theorem chart_entry (b : Potential U G) (a : A (GX X G) U 1)
    (h : ANNS.Integral.CechSimplicial.coboundary (complexes U) G 0 0 b =
      SingularEdge.embed U G 1 a)
    (i j : ι) (x : X) (hi : x ∈ U i) (hj : x ∈ U j) :
    atVertex b j x - atVertex b i x =
      entry a i j x := by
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
  exact e.symm.trans (entry_eq a ![i,j]
    (SingularEdge.point (U := U) ![i,j] ⟨s,hs⟩)).symm

theorem path_potentials (hu : iSup U = ⊤) (a : A (GX X G) U 1)
    (ha : d (GX X G) U 1 a = 0) (c : SingularCycles X G)
    (e : SingularEdge.toSingular hu G 1 (cl a ha) = singularClass c) :
    ∃ v : ι → X → G,
      (∀ i j x, x ∈ U i → x ∈ U j → v j x - v i x = entry a i j x) ∧
      (∀ i {x y : X} (p : Path x y), Set.range p ⊆ U i →
        c.val (pathSimplex p) = v i x - v i y) := by
  obtain ⟨b,hb,hb'⟩ := path_primitive hu a ha c e
  exact ⟨atVertex b,chart_entry b a hb,fun i _ _ p ↦ path_difference b c hb' i p⟩

theorem path_sum {x : X} (a : A (GX X G) U 1) (c : SingularCycles X G)
    (t : ℕ → I) (j : ℕ → ι) (hu : iSup U = ⊤) (ha : d (GX X G) U 1 a = 0)
    (e : SingularEdge.toSingular hu G 1 (cl a ha) = singularClass c)
    (γ : Path x x) (n : ℕ) (h₀ : t 0 = 0) (h₁ : t (n+1) = 1) (hj : j 0 = j n)
    (ht : ∀ k ≤ n, t k ≤ t (k+1))
    (hs : ∀ k ≤ n, Set.MapsTo γ (Set.Icc (t k) (t (k+1))) (U (j k))) :
    c.val (pathSimplex γ) =
      ∑ k ∈ Finset.range n, entry a (j k) (j (k+1)) (γ (t (k+1))) := by
  obtain ⟨v,hv,hp⟩ := path_potentials hu a ha c e
  have E := telescope γ c a t j v hv hp n ht hs
  rw [h₀,h₁,Path.subpath_zero_one,
    show pathSimplex (γ.cast γ.source γ.target) = pathSimplex γ from rfl,γ.source,γ.target,hj,sub_self,zero_add] at E
  exact E

end ANNS.ChapterII.OrderedCech.TopologicalComparison.DegreeOne
