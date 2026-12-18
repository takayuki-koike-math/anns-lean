module

public import Oka.CompactTraceGluing

/-! Softness restricts along arbitrary inclusions. A flasque sheaf is acyclic after inverse image on any compact subset. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.CompactTrace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Cartan Transfer
variable {X : Type} [TopologicalSpace X]
variable {Z : Set X} {F G : AbSheaf X} {U V : Opens X} {W : Opens Z} {K L : Set Z}

variable [T2Space X]

theorem sections_onto (h : IsCompact Z) (s : ASec (inv Z F) ⊤) :
    ∃ (U : Opens X) (i : Z ⊆ U) (t : ASec F U), restrictTop Z F U i t = s := by
  let _ := isCompact_iff_compactSpace.mp h
  obtain ⟨U,a,b,t,e⟩ := lift s isCompact_univ (subset_univ _)
  refine ⟨U,fun x hx => a (a := ⟨x,hx⟩) trivial,t,?_⟩
  rw [restrictTop,AddMonoidHom.comp_apply,e,rr_rr,rr_id]

theorem soft (Z : Set X) (h : CompactSoft.Soft F) : CompactSoft.Soft (inv Z F) := by
  intro W s K k i
  obtain ⟨U,a,b,t,e⟩ := lift s k i
  obtain ⟨u,V,c,j,r⟩ := h t (k.image continuous_subtypeVal) (image_subset_iff.mpr a)
  refine ⟨restrictTop Z F ⊤ (subset_univ _) u,tr Z V,image_subset_iff.mp c,(tr_mono Z j).trans b,?_⟩
  rw [restrictTop,AddMonoidHom.comp_apply,rr_rr,← onSec_res Z F (show V ≤ ⊤ from le_top),
    r,onSec_res,e,rr_rr]

theorem acyclic (h : IsCompact Z) (k : TopCat.Sheaf.IsFlasque F) (n : ℕ) :
    Subsingleton ((inv Z F).H (n+1)) := by
  let _ := isCompact_iff_compactSpace.mp h
  exact (soft Z (CompactSoft.flasque k)).acyclic n
end Oka.Grauert.CompactTrace
