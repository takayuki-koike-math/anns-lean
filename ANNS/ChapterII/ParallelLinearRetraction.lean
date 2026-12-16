module

public import ANNS.ChapterII.ParallelLinearSmooth

/-! # ANNS II.3.65, II.3.73, II.3.83. Local generalized inverses in parallel frames, without splitting the local system. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.Rect

open Set Function Filter Topology CousinData CousinData.Cocycle
open scoped ContDiff Manifold
set_option synthInstance.maxSize 65536
variable {ι κ M G H : Type*} [TopologicalSpace M]
    [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    {c : Cocycle ι M G} {d : Cocycle κ M H}
    {r s : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [DistribMulAction H (Fin s → ℂ)] [SMulCommClass H ℂ (Fin s → ℂ)]
local notation "Src" => (Fin r → ℂ)
local notation "Tgt" => (Fin s → ℂ)
variable (P : Hom c d id r s) (hc : c.IsFlat) (hd : d.IsFlat) (i : ι) (j : κ)


theorem generalized_inverse {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] (f : V →ₗ[ℂ] W) :
    ∃ g : W →ₗ[ℂ] V, ∀ v, f (g (f v)) = f v := by
  obtain ⟨b,hb⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨g,hg⟩ := b.exists_extend
  refine ⟨g,fun v ↦ ?_⟩
  have e : g (f v) = b (f.rangeRestrict v) := LinearMap.congr_fun hg (f.rangeRestrict v)
  rw [e]
  exact congrArg Subtype.val (LinearMap.congr_fun hb (f.rangeRestrict v))

def back (c : Cocycle ι M G) (d : Cocycle κ M H)
    (i : ι) (j : κ) (L : Tgt →ₗ[ℂ] Src) (x : M) : Tgt →ₗ[ℂ] Src :=
  (DistribMulAction.toLinearEquiv ℂ Src (c.transition (c.cover x).choose i x)).toLinearMap.comp
    (L.comp (DistribMulAction.toLinearEquiv ℂ Tgt (d.transition j (d.cover x).choose x)).toLinearMap)

theorem back_matrix (L : Tgt →ₗ[ℂ] Src) (k : κ) (l : ι) {x : M}
    (hi : x ∈ c.U i) (hj : x ∈ d.U j) (hk : x ∈ d.U k) (hl : x ∈ c.U l) (v : Tgt) :
    matrix d c id (back c d i j L) k l x v =
      c.transition l i x • L (d.transition j k x • v) := by
  change c.transition l (c.cover x).choose x • (c.transition (c.cover x).choose i x •
    L (d.transition j (d.cover x).choose x • (d.transition (d.cover x).choose k x • v))) = _
  rw [← mul_smul,← mul_smul,c.cocycle _ _ _ _ hl (c.cover x).choose_spec hi,
    d.cocycle _ _ _ _ hj (d.cover x).choose_spec hk]

include hc hd in
theorem back_parallel (L : Tgt →ₗ[ℂ] Src) (k : κ) (l : ι) {x : M}
    (hi : x ∈ c.U i) (hj : x ∈ d.U j) (hk : x ∈ d.U k) (hl : x ∈ c.U l) :
    ∀ᶠ z in 𝓝 x, matrix d c id (back c d i j L) k l z = matrix d c id (back c d i j L) k l x := by
  filter_upwards [(c.isOpen_U i).eventually_mem hi,(d.isOpen_U j).eventually_mem hj,
    (d.isOpen_U k).eventually_mem hk,(c.isOpen_U l).eventually_mem hl,
    FlatMaps.transition_constant c hc l i hl hi,FlatMaps.transition_constant d hd j k hj hk]
    with y hy hz hw ht he hf
  apply LinearMap.ext
  intro v
  rw [back_matrix _ _ _ _ _ hy hz hw ht,back_matrix _ _ _ _ _ hi hj hk hl,he,hf]

end ANNS.ChapterII.LocalDeRham.Rect
