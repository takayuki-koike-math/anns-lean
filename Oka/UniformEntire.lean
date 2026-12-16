module

public import Oka.UniformBaire
public import Oka.CutJetControl

/-! A submodule condition on the germs of a tuple of entire functions defines a closed real subspace. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Uniformity
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Cut
open scoped Entire Charts
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
variable {I : Type} [Fintype I]

variable (p : V) (P : Submodule (HolGerm V) (I → HolGerm V))

def test : Submodule ℝ (I → Entire.E V) where
  carrier := {x | (fun i => Entire.germ p (x i)) ∈ P}
  zero_mem' := by
    change (fun _ : I => Entire.germ p 0) ∈ P
    simp only [map_zero]
    exact P.zero_mem
  add_mem' := by
    intro x y hx hy
    change (fun i => Entire.germ p ((x+y) i)) ∈ P
    simp only [Pi.add_apply,map_add]
    exact P.add_mem hx hy
  smul_mem' := by
    intro r x hx
    let t := Charts.ground (Entire.algebra V) (Entire.Region V) r
    have e : (fun i => Entire.germ p ((r • x) i)) =
        Entire.germ p t • (fun i => Entire.germ p (x i)) := by
      funext i
      rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,← map_mul]
      exact congrArg (Entire.germ p) (Charts.Context.real (A := Entire.algebra V) _ r (x i))
    change (fun i => Entire.germ p ((r • x) i)) ∈ P
    rw [e]
    exact P.smul_mem _ hx

theorem closed : IsClosed (test p P : Set (I → Entire.E V)) := by
  apply isClosed_of_closure_subset
  intro y hy
  obtain ⟨x,hx,h⟩ := mem_closure_iff_seq_limit.mp hy
  have he (i) : Tendsto (fun n => y i - x n i) atTop (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := y i)).sub (tendsto_pi_nhds.mp h i)
  change (fun i => Entire.germ p (y i)) ∈ P
  apply Entire.limit p P he
  intro n
  simp only [sub_sub_cancel]
  exact hx n
end Oka.Grauert.Uniformity
