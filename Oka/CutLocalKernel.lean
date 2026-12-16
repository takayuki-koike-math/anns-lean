module

public import Oka.CutPlace

/-! Relations at a point form a submodule over the ambient local ring, even when the chart image is singular. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Cut
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf Montel
variable {X : Type} [TopologicalSpace X] {A : Functions X} {M : SheafOfModules.{0} A.R}
variable {U W L : Opens X} {I : Type} [Fintype I]
namespace Place
variable (D : Place A W) (p : W) (i : W ≤ U) (s : I → Sec M U)



def kernel : Submodule (HolGerm D.V) (I → HolGerm D.V) where
  carrier := {v | ∃ (f : I → D.V → ℂ) (h : ∀ r, AnalyticAt ℂ (f r) (D.j p)),
    (∀ r, germAt (f r) (D.j p) (h r) = v r) ∧
    ∃ (L : Opens X) (l : L ≤ W), p.val ∈ L ∧ ∃ y : Row A.R I L,
      lin s (l.trans i) y = 0 ∧ ∀ r (z : L), A.ev z (y r) = f r (D.j (Opens.inclusion l z))}
  zero_mem' := by
    refine ⟨fun _ _ => 0,fun _ => analyticAt_const,fun _ => rfl,W,le_rfl,p.property,0,?_,?_⟩
    · simp [lin]
    · simp
  add_mem' := by
    rintro u v ⟨f,hf,ef,L,l,hl,x,hx,ex⟩ ⟨g,hg,eg,K,k,hk,y,hy,ey⟩
    let a : L ⊓ K ≤ L := inf_le_left
    let b : L ⊓ K ≤ K := inf_le_right
    refine ⟨fun r z => f r z + g r z,fun r => (hf r).add (hg r),fun r => ?_,
      L ⊓ K,a.trans l,⟨hl,hk⟩,cut a x + cut b y,?_,?_⟩
    · rw [Pi.add_apply,← ef,← eg]; rfl
    · rw [lin_add,← lin_cut s (l.trans i) x a,← lin_cut s (k.trans i) y b,hx,hy]
      simp
    · intro r z
      simp only [Pi.add_apply,cut,map_add,A.res,ex,ey]
  smul_mem' := by
    rintro c u ⟨f,hf,ef,L,l,hl,x,hx,ex⟩
    obtain ⟨g,hg,rfl⟩ := exists_germAt_representative c (D.j p)
    obtain ⟨K,k,hk,y,ey⟩ := D.local_pull p hg
    let a : L ⊓ K ≤ L := inf_le_left
    let b : L ⊓ K ≤ K := inf_le_right
    refine ⟨fun r z => g z * f r z,fun r => hg.mul (hf r),fun r => ?_,
      L ⊓ K,a.trans l,⟨hl,hk⟩,ρ A.R b y • cut a x,?_,?_⟩
    · rw [Pi.smul_apply,← ef]; rfl
    · rw [lin_smul,← lin_cut s (l.trans i) x a,hx,rst_zero,smul_zero]
    · intro r z
      simp only [Pi.smul_apply,smul_eq_mul,cut,map_mul,A.res,ex,ey]

end Place

end Oka.Grauert.Cut
