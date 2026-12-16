module

public import Oka.SolvedRelations

/-! Simultaneous finite systems with values in a coherent sheaf. No commutation of scalars is required. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Transfer
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open AnalyticSheaf SiteSections
variable {Y : Type} [TopologicalSpace Y] {R : TopCat.Sheaf RingCat (TopCat.of Y)}
variable {U V W T : Opens Y} {I L K : Type}

variable (M : SheafOfModules R) [Fintype I] [Fintype L]

theorem eliminate (s : I → Sec M U) (i : V ≤ U) (G : L → I → Coeff R V)
    (j : W ≤ V) (b : L → Coeff R W) :
    Equation M (fun l => ∑ u, G l u • rst M i (s u)) j b ↔
      Equation M s (j.trans i) (fun u => ∑ l, b l * ρ R j (G l u)) := by
  simp only [Equation,rst_sum,rst_smul,rst_rst,Finset.smul_sum,Finset.sum_smul,mul_smul]
  rw [Finset.sum_comm]

omit [Fintype L] in
theorem solved_system (h : Coherent R M) (s : K → I → Sec M U) (p : Y) (hp : p ∈ U)
    (A : Finset K) : Solved R U p I (fun i a => ∀ k ∈ A, Equation M (s k) i a) := by
  induction A using Finset.induction_on with
  | empty =>
    refine ⟨U,le_rfl,hp,I,inferInstance,fun l u => if l = u then 1 else 0,by simp,?_⟩
    intro W j a _ q hq
    exact ⟨W,le_rfl,hq,a,by intro u; simp [apply_ite]⟩
  | @insert k A hk ih =>
    obtain ⟨V,i,hV,L,fl,G,hG,hgen⟩ := ih
    let t : L → Sec M V := fun l => ∑ u, G l u • rst M i (s k u)
    obtain ⟨W,j,hW,N,fn,H,hH,hspan⟩ := solved M V h t p hV
    let F (n : N) (u : I) := ∑ l, H n l * ρ R j (G l u)
    refine ⟨W,j.trans i,hW,N,fn,F,?_,?_⟩
    · intro n k' hk'
      apply (eliminate M (s k') i G j (H n)).mp
      rcases Finset.mem_insert.mp hk' with rfl | h'
      · exact hH n
      · have hz (l) : (∑ u, G l u • rst M i (s k' u)) = 0 := hG l k' h'
        simp only [Equation,hz,rst_zero,smul_zero,Finset.sum_const_zero]
    · intro W' j' a ha q hq
      obtain ⟨T,r,hqT,b,hb⟩ := hgen W' (j'.trans j) a
        (fun y hy => ha y (Finset.mem_insert_of_mem hy)) q hq
      have he : Equation M t (r.trans (j'.trans j)) b := by
        apply (eliminate M (s k) i G _ _).mpr
        simp only [hb]
        exact Equation.restrict M (ha k (Finset.mem_insert_self ..)) r
      obtain ⟨Q,g,hqQ,c,hc⟩ := hspan T (r.trans j') b he q hqT
      refine ⟨Q,g.trans r,hqQ,c,?_⟩
      intro u
      have hd := congrArg (ρ R g) (hb u)
      simp only [map_sum,map_mul,rr] at hd
      refine Eq.trans ?_ hd
      simp only [F,map_sum,map_mul,rr,Finset.mul_sum,← mul_assoc]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul,hc]

omit [Fintype L] in
theorem solved_all [Fintype K] (h : Coherent R M) (s : K → I → Sec M U) (p : Y) (hp : p ∈ U) :
    Solved R U p I (fun i a => ∀ k, Equation M (s k) i a) := by
  simpa only [Finset.mem_univ,forall_const] using solved_system M h s p hp Finset.univ

end Oka.Transfer
