module

public import Oka.CompactSoftSections

/-! Patching local lifts modulo a soft kernel. -/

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

theorem Soft.split [T2Space X] (h : Soft F) (k : IsCompact K)
    (l : IsCompact L) (a : K ⊆ U) (b : L ⊆ V) (s : ASec F (U ⊓ V)) :
    ∃ P Q : Opens X, K ⊆ P ∧ L ⊆ Q ∧ ∃ i : P ≤ U, ∃ j : Q ≤ V,
      ∃ u : ASec F P, rr F (inf_le_inf i j) s = rr F inf_le_left u := by
  obtain ⟨w,W,m,r,e⟩ := h s (k.inter_right l.isClosed) (inter_subset_inter a b)
  obtain ⟨P,Q,hP,hQ,i,j,d⟩ := shrink k l a b m
  refine ⟨P,Q,hP,hQ,i,j,rr F le_top w,?_⟩
  have t := congrArg (rr F d) e
  rw [rr_rr,rr_rr] at t
  rw [rr_rr]
  exact t.symm

theorem join [T2Space X] (e : S.ShortExact) (h : Soft S.X₁)
    (s : ASec S.X₃ U) (k : IsCompact K) (l : IsCompact L)
    (p : Lifts S s K) (q : Lifts S s L) : Lifts S s (K ∪ L) := by
  obtain ⟨A,ha,i,u,hu⟩ := p
  obtain ⟨B,hb,j,v,hv⟩ := q
  obtain ⟨d,hd⟩ := TopCat.Sheaf.sections_exact_of_left_exact e.exact e.mono_f
    (rr S.X₂ (inf_le_left (a := A) (b := B)) u - rr S.X₂ inf_le_right v) (by
      rw [map_sub,← rr_aa,← rr_aa,hu,hv,rr_rr,rr_rr,sub_self])
  obtain ⟨P,Q,ap,bq,m,n,w,he⟩ := h.split k l ha hb d
  have hh := congrArg (rr S.X₂ (inf_le_inf m n)) hd
  rw [rr_aa,he,map_sub,rr_rr,rr_rr] at hh
  obtain ⟨r,hp,hq⟩ := glue_two S.X₂ (rr S.X₂ m u - aa S.f P w)
    (rr S.X₂ n v) (by
      rw [map_sub,rr_rr,rr_aa,rr_rr,hh,sub_sub_cancel])
  refine ⟨P ⊔ Q,union_subset_union ap bq,sup_le (m.trans i) (n.trans j),r,
    eq_two S.X₃ _ _ ?_ ?_⟩
  · rw [rr_aa,hp,map_sub,aa_zero,sub_zero,← rr_aa,hu,rr_rr,rr_rr]
  · rw [rr_aa,hq,← rr_aa,hv,rr_rr,rr_rr]
end Oka.Grauert.CompactSoft
