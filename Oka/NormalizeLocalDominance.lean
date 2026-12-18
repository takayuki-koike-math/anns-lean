module

public import Oka.NormalizeModificationDense
public import Oka.NormalizeNonzeroCriterion
public import Oka.RingedArrowScalars

/-! Modifications pull back locally dense sets and non-zero-divisors. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {p x y : X} {U D : Opens X} {f g : X → ℂ}
variable {r s : Y → ℂ}
variable {j : TopCat.of Y ⟶ TopCat.of X} {q : Y}
variable {u : Grauert.Map B A j}
variable (h : IsModification u)

namespace IsModification

include h

theorem local_dominance {S : Set X} (d : ∀ᶠ y in 𝓝 (j q), y ∈ closure S) :
    q ∈ closure (j ⁻¹' S) := by
  obtain ⟨U,t,e⟩ := h.generic
  obtain ⟨K,o,l,m⟩ := mem_nhds_iff.mp ((j.hom.continuous.tendsto q).eventually d)
  apply mem_closure_iff.mpr
  intro D i hq
  obtain ⟨z,⟨hz,hk⟩,hu⟩ := t.inter_open_nonempty _ (i.inter l) ⟨q,hq,m⟩
  have b : IsOpenMap (fun w : pre j U => j w.val) :=
    U.isOpen.isOpenMap_subtypeVal.comp e.emb.isOpenMap
  have r : j z ∈ closure S := o hk
  obtain ⟨_,⟨w,hw,rfl⟩,a⟩ := mem_closure_iff.mp r _
    (b _ (i.preimage continuous_subtypeVal)) ⟨⟨z,hu⟩,hz,rfl⟩
  exact ⟨w.val,hw,a⟩

theorem pull_nonzero (q : Y) {x : baseStalk A (j q)}
    (hx : x ∈ nonZeroDivisors (baseStalk A (j q))) :
    Ringed.scalar u.ringMap q x ∈ nonZeroDivisors (baseStalk B q) := by
  obtain ⟨U,_,hp,s,rfl⟩ := StalkRing.repr x (show j q ∈ (⊤ : Opens X) from trivial)
  rw [Ringed.scalar_germ]
  apply (nonzero_criterion h.source _ _).mpr
  have e : {y | sectionFn B (pre j U) (pull u.ringMap U s) y ≠ 0} =
      j ⁻¹' {x | sectionFn A U s x ≠ 0} := by
    ext y
    change sectionFn B _ _ y ≠ 0 ↔ sectionFn A _ _ (j y) ≠ 0
    by_cases b : y ∈ pre j U
    · rw [sectionFn_apply _ b,u.ev,sectionFn_apply _ (show j y ∈ U from b)]
    unfold sectionFn
    rw [dite_eq_right b,dite_eq_right (show j y ∉ U from b)]
  rw [e]
  exact ((j.hom.continuous.tendsto q).eventually (section_dense h.target hx).eventually_nhds).mono
    fun _ i => h.local_dominance i

end IsModification
end Oka.Grauert.Normalize
