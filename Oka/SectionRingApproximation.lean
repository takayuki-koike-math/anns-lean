module

public import Oka.SectionRingPowers

/-! At every point global functions on a Stein space represent arbitrary finite jets, and the jet algebra is a global quotient. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.SectionRing
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein StalkRing RegularSequence AnalyticSpace SteinFactor
variable {X Y Z : AnalyticSpace} {I J : Type} [Fintype I] [Fintype J]
variable {W : AnalyticSpace} {x : X} {y : Y} {z : Z} {w : W}
variable {d n : ℕ}

open IsLocalRing

theorem approximate (H : IsStein X.A) (x : X) (n : ℕ) (r : X.LocalRing x) :
    ∃ s : Obj X, r - global X.R x s ∈ maximalIdeal (X.LocalRing x) ^ n := by
  obtain ⟨m,v,hv⟩ := Submodule.fg_iff_exists_fin_generating_family.mp (vanishing_fg H x)
  have t : Ideal.span (Set.range v) = vanishing x := hv
  let w := global X.R x ∘ v
  have l : Ideal.span (Set.range w) = maximalIdeal (X.LocalRing x) := by
    rw [Set.range_comp,← Ideal.map_span,t,vanishing_stalk H]
  induction n generalizing r with
  | zero => exact ⟨0,by rw [pow_zero,Ideal.one_eq_top]; exact Submodule.mem_top⟩
  | succ n ih =>
    let c := X.scalars (X.residue x r)
    have z : r - global X.R x c ∈ Ideal.span (Set.range w) := by
      rw [l,maximal_iff,map_sub]
      exact sub_eq_zero.mpr (X.residue_scalar x _).symm
    obtain ⟨u,e⟩ := Ideal.mem_span_range_iff_exists_fun.mp z
    choose s hs using fun i => ih (u i)
    refine ⟨c + ∑ i, s i * v i,?_⟩
    rw [map_add,← sub_sub,← e,map_sum,← Finset.sum_sub_distrib,pow_succ]
    apply Ideal.sum_mem
    intro i _
    rw [map_mul]
    change u i * w i - _ * w i ∈ _
    rw [← sub_mul]
    exact Ideal.mul_mem_mul (hs i) (l ▸ Ideal.subset_span (Set.mem_range_self i))

abbrev jet (x : X) (k : ℕ) :=
  (Ideal.Quotient.mk (maximalIdeal (X.LocalRing x) ^ k)).comp (global X.R x)

theorem jet_surjective (H : IsStein X.A) (x : X) (k : ℕ) : Function.Surjective (jet x k) := by
  intro z
  obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨s,u⟩ := approximate H x k r
  exact ⟨s,(Ideal.Quotient.eq.mpr u).symm⟩

theorem ker_jet (H : IsStein X.A) (x : X) (k : ℕ) :
    RingHom.ker (jet x k) = vanishing x ^ k := by
  ext s
  rw [power_iff H,RingHom.mem_ker]
  exact Ideal.Quotient.eq_zero_iff_mem

def jetEquiv (H : IsStein X.A) (x : X) (k : ℕ) :
    (Obj X ⧸ vanishing x ^ k) ≃+* (X.LocalRing x ⧸ maximalIdeal (X.LocalRing x) ^ k) :=
  (Ideal.quotEquivOfEq (ker_jet H x k).symm).trans
    (RingHom.quotientKerEquivOfSurjective (jet_surjective H x k))
end Oka.Grauert.AnalyticSpace.SectionRing
