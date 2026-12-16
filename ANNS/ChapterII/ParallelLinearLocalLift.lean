module

public import ANNS.ChapterII.ParallelLinearRetraction

/-! # ANNS II.3.65, II.3.73, II.3.83. On a neighborhood, one fixed generalized inverse lifts the whole image. -/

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


theorem back_right (L : Tgt →ₗ[ℂ] Src) (x : M)
    (h : ∀ v, matrix c d id P.val i j x (L (matrix c d id P.val i j x v)) =
      matrix c d id P.val i j x v)
    (w : Tgt) (hw : w ∈ LinearMap.range (P.val x)) :
    P.val x (back c d i j L x w) = w := by
  obtain ⟨v,rfl⟩ := hw
  let a := DistribMulAction.toLinearEquiv ℂ Src (c.transition (c.cover x).choose i x)
  let b := DistribMulAction.toLinearEquiv ℂ Tgt (d.transition j (d.cover x).choose x)
  obtain ⟨u,rfl⟩ := a.surjective v
  exact b.injective (h u)

include hc hd in
/-- Even simultaneous lifting for all degrees is local in the base.
This assertion has no rank or surjectivity hypothesis. -/
theorem inverse_near {U : Opens M} {x : M} (hx : x ∈ U) :
    ∃ (V : Opens M), x ∈ V ∧ V ≤ U ∧ ∃ W : M → Tgt →ₗ[ℂ] Src,
      (∀ k l y, y ∈ V → y ∈ d.U k → y ∈ c.U l →
        ∀ᶠ z in 𝓝 y, matrix d c id W k l z = matrix d c id W k l y) ∧
      (∀ y ∈ V, ∀ w ∈ LinearMap.range (P.val y), P.val y (W y w) = w) := by
  obtain ⟨i,hi⟩ := c.cover x
  obtain ⟨j,hj⟩ := d.cover x
  obtain ⟨L,hL⟩ := generalized_inverse (matrix c d id P.val i j x)
  have hm : ∀ᶠ y in 𝓝 x, y ∈ U ∧ y ∈ c.U i ∧ y ∈ d.U j ∧
      matrix c d id P.val i j y = matrix c d id P.val i j x := by
    filter_upwards [U.isOpen.eventually_mem hx,(c.isOpen_U i).eventually_mem hi,
      (d.isOpen_U j).eventually_mem hj,P.parallel i j x hi hj] with y hy hu hv he
    exact ⟨hy,hu,hv,he⟩
  obtain ⟨V,hV,ho,hx'⟩ := mem_nhds_iff.mp hm
  refine ⟨⟨V,ho⟩,hx',fun _ hy ↦ (hV hy).1,back c d i j L,?_,?_⟩
  · intro k l y hy
    exact back_parallel hc hd i j L k l (hV hy).2.1 (hV hy).2.2.1
  · intro y hy
    apply back_right P i j L y
    rw [(hV hy).2.2.2]
    exact hL

end ANNS.ChapterII.LocalDeRham.Rect
