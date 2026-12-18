module

public import Oka.ForsterUnit

/-! If constants and a finite tuple span all first jets then the tuple shifted by its values generates the maximal ideal. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Forster
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein AnalyticSpace ComplexStalk LocalRank
variable {X : AnalyticSpace} {M : SheafOfModules.{0} X.R} {n d : ℕ} {x : X}

namespace First
open IsLocalRing
variable {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
variable (e : R →+* ℂ) (c : ℂ →+* R)
variable (k : ∀ z, e (c z) = z) (h : ∀ r, r ∈ maximalIdeal R ↔ e r = 0)

def centered : R →+ R := (AddMonoidHom.id R) - (c.comp e).toAddMonoidHom

omit [IsLocalRing R] [IsNoetherianRing R] in
theorem centered_eq (u : R) : centered e c u = u - c (e u) := rfl

include h k in
theorem center_span {I : Type} [Fintype I] (u : I → R)
    (j : ∀ z : R, ∃ a : I → ℂ, z - ∑ i, c (a i) * u i ∈ maximalIdeal R ^ 2) :
    maximalIdeal R = Ideal.span (Set.range fun i => u i - c (e (u i))) := by
  let m := maximalIdeal R
  let L := Ideal.span (Set.range fun i => u i - c (e (u i)))
  refine le_antisymm ?_ (Ideal.span_le.mpr ?_)
  · refine Submodule.le_of_le_smul_of_le_jacobson (IsNoetherian.noetherian m)
      ((maximalIdeal_le_jacobson (⊥ : Ideal R)).trans Ideal.jacobson_bot.le) ?_
    intro z hz
    obtain ⟨a,ha⟩ := j z
    let v := ∑ i, c (a i) * u i
    have hv : v ∈ m := by
      have b : z - v ∈ m := (Ideal.pow_le_self (by decide : (2:ℕ) ≠ 0)) ha
      exact sub_sub_cancel z v ▸ m.sub_mem hz b
    have hl : v ∈ L := by
      have q : centered e c v = v := by rw [centered_eq,(h v).mp hv,map_zero,sub_zero]
      rw [← q]
      unfold v
      rw [map_sum]
      apply Ideal.sum_mem
      intro i _
      rw [centered_eq,map_mul,k,map_mul,← mul_sub]
      exact L.mul_mem_left _ (Ideal.subset_span (Set.mem_range_self i))
    rw [pow_two] at ha
    exact Submodule.mem_sup.mpr ⟨v,hl,z-v,ha,add_sub_cancel ..⟩
  rintro _ ⟨i,rfl⟩
  exact (h _).mpr (by rw [map_sub,k,sub_self])

end First
end Oka.Grauert.Forster
