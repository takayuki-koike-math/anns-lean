module

public import Oka.ForsterBasis
public import Oka.StalkNakayama

/-! A matrix of germs with full row span on the residue field spans the entire free module over the local ring. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Forster
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein AnalyticSpace ComplexStalk LocalRank
variable {X : AnalyticSpace} {M : SheafOfModules.{0} X.R} {n d : ℕ} {x : X}

open IsLocalRing
variable {R : Type} [CommRing R] {I J : Type} [Fintype I] [Fintype J]

theorem in_power (m : Ideal R) (x : I → R) (h : ∀ i, x i ∈ m) :
    x ∈ m • (⊤ : Submodule R (I → R)) := by
  have he : (∑ i, x i • (Pi.single i (1 : R) : I → R)) = x := by
    funext i
    rw [Finset.sum_apply,Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj.symm]
    · simp
  rw [← he]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem_smul (h i) Submodule.mem_top

theorem span_residue [IsLocalRing R] (e : R →+* ℂ) (c : ℂ →+* R)
    (h : ∀ z, e (c z) = z) (l : ∀ r, e r = 0 → r ∈ maximalIdeal R)
    (u : J → I → R)
    (g : Submodule.span ℂ (Set.range fun j i => e (u j i)) = ⊤) :
    Submodule.span R (Set.range u) = ⊤ := by
  apply top_unique
  refine Submodule.le_of_le_smul_of_le_jacobson Module.Finite.fg_top
    ((maximalIdeal_le_jacobson (⊥ : Ideal R)).trans Ideal.jacobson_bot.le) ?_
  intro x _
  rw [← Fintype.range_linearCombination,LinearMap.range_eq_top] at g
  obtain ⟨a,ha⟩ := g (e ∘ x)
  let y := ∑ j, c (a j) • u j
  refine Submodule.mem_sup.mpr ⟨y,Submodule.sum_mem _ (fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))),
    x - y,in_power _ _ ?_,add_sub_cancel ..⟩
  intro i
  apply l
  have k := congrFun ha i
  simp only [Fintype.linearCombination_apply,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,Function.comp_apply] at k
  simp only [y,Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,map_sub,
    map_sum,map_mul,h,k,sub_self]
end Oka.Grauert.Forster
