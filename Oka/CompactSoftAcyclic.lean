module

public import Oka.CompactSoftPatching

/-! Acyclicity of soft abelian sheaves on compact Hausdorff spaces. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.CompactSoft
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Cartan Transfer
variable {X : Type} [TopologicalSpace X] {U V W : Opens X} {K L Z : Set X}
variable {F G : AbSheaf X} {S : ShortComplex (AbSheaf X)}
variable [T2Space X]

theorem near (e : S.ShortExact) (h : Soft S.X₁) (s : ASec S.X₃ U)
    (k : IsCompact K) (i : K ⊆ U) : Lifts S s K := by
  refine patches k _ (empty s) (fun _ _ => join e h s) ?_
  intro x hx
  obtain ⟨W,j,hw,t,ht⟩ := aa_lift S.g e.epi_g s x (i hx)
  exact ⟨W,hw,fun _ _ tW => ⟨W,tW,j,t,ht⟩⟩

theorem Soft.quotient (e : S.ShortExact) (h : Soft S.X₁) (g : Soft S.X₂) :
    Soft S.X₃ := by
  intro U s K k i
  obtain ⟨V,j,a,t,r⟩ := near e h s k i
  obtain ⟨u,W,w,b,m⟩ := g t k j
  exact ⟨aa S.g _ u,W,w,b.trans a,by rw [rr_aa,m,← rr_aa,r,rr_rr]⟩

theorem Soft.onto [CompactSpace X] (e : S.ShortExact) (h : Soft S.X₁) :
    Function.Surjective (aa S.g ⊤) := by
  intro s
  obtain ⟨V,j,i,t,r⟩ := near e h s isCompact_univ (subset_univ _)
  have v : V = ⊤ := top_unique j
  subst V
  exact ⟨t,r.trans (rr_id _ _)⟩

theorem Soft.acyclic [CompactSpace X] (h : Soft F) (n : ℕ) :
    Subsingleton (F.H (n+1)) := by
  induction n generalizing F with
  | zero => exact vanish_one F (h.onto (step_exact F))
  | succ n ih =>
    exact shift_vanish F _ (ih (h.quotient (step_exact F)
      (flasque (inj_flasque (Injective.under F)))))
end Oka.Grauert.CompactSoft
