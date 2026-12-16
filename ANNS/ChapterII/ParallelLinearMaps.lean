module

public import ANNS.ChapterI.FlatMapComposition

/-! # ANNS II.3.65, II.3.73, II.3.83. Rectangular parallel morphisms with arbitrary source and target groups. -/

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
variable {ι κ M N G H : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    {c : Cocycle ι M G} {d : Cocycle κ N H} {f : N → M}
    {r s : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [DistribMulAction H (Fin s → ℂ)] [SMulCommClass H ℂ (Fin s → ℂ)]

/-- A fiber map in the two specified parallel frames. It need not be invertible. -/
def matrix (c : Cocycle ι M G) (d : Cocycle κ N H) (f : N → M)
    (w : N → (Fin r → ℂ) →ₗ[ℂ] (Fin s → ℂ)) (i : ι) (j : κ) (y : N) :
    (Fin r → ℂ) →ₗ[ℂ] (Fin s → ℂ) :=
  (DistribMulAction.toLinearEquiv ℂ (Fin s → ℂ) (d.transition j (d.cover y).choose y)).toLinearMap.comp
    ((w y).comp (DistribMulAction.toLinearEquiv ℂ (Fin r → ℂ)
      (c.transition (c.cover (f y)).choose i (f y))).toLinearMap)

theorem matrix_apply (w : N → (Fin r → ℂ) →ₗ[ℂ] (Fin s → ℂ)) (i : ι) (j : κ)
    (y : N) (v : Fin r → ℂ) :
    matrix c d f w i j y v = d.transition j (d.cover y).choose y •
      w y (c.transition (c.cover (f y)).choose i (f y) • v) := rfl

/-- Parallel linear maps between flat bundles, written in the direction of pullback. -/
def maps (c : Cocycle ι M G) (d : Cocycle κ N H) (f : N → M) (r s : ℕ)
    [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [DistribMulAction H (Fin s → ℂ)] [SMulCommClass H ℂ (Fin s → ℂ)] :
    Submodule ℂ (N → (Fin r → ℂ) →ₗ[ℂ] (Fin s → ℂ)) where
  carrier := {w | ∀ i j y, f y ∈ c.U i → y ∈ d.U j →
    ∀ᶠ z in 𝓝 y, matrix c d f w i j z = matrix c d f w i j y}
  zero_mem' i j y _ _ := by
    filter_upwards with z
    apply LinearMap.ext
    intro v
    simp only [matrix_apply,Pi.zero_apply,LinearMap.zero_apply,smul_zero]
  add_mem' {a b} ha hb i j y hi hj := by
    filter_upwards [ha i j y hi hj,hb i j y hi hj] with z ea eb
    apply LinearMap.ext
    intro v
    have h (x : N) : matrix c d f (a+b) i j x v =
        matrix c d f a i j x v + matrix c d f b i j x v :=
      smul_add _ _ _
    rw [h,h,ea,eb]
  smul_mem' t a ha i j y hi hj := by
    filter_upwards [ha i j y hi hj] with z ea
    apply LinearMap.ext
    intro v
    have h (x : N) : matrix c d f (t • a) i j x v = t • matrix c d f a i j x v :=
      smul_comm (d.transition j (d.cover x).choose x) t _
    rw [h,h,ea]

abbrev Hom (c : Cocycle ι M G) (d : Cocycle κ N H) (f : N → M) (r s : ℕ)
    [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [DistribMulAction H (Fin s → ℂ)] [SMulCommClass H ℂ (Fin s → ℂ)] :=
  ↥(maps c d f r s)

namespace Hom

theorem parallel (P : Hom c d f r s) (i : ι) (j : κ) (y : N)
    (hi : f y ∈ c.U i) (hj : y ∈ d.U j) :
    ∀ᶠ z in 𝓝 y, matrix c d f P.val i j z = matrix c d f P.val i j y :=
  P.property i j y hi hj

def ofAlong {b : Cocycle κ N G} (P : FlatMaps.Along c b f) : Hom c b f r r where
  val y := (DistribMulAction.toLinearEquiv ℂ (Fin r → ℂ) (P.val y)).toLinearMap
  property i j y hi hj := by
    filter_upwards [P.parallel i j y hi hj] with z hz
    apply LinearMap.ext
    intro v
    have e (x : N) : FlatMaps.change c b f P.val i j x • v =
        b.transition j (b.cover x).choose x •
          P.val x • c.transition (c.cover (f x)).choose i (f x) • v := by
      simp only [FlatMaps.change,mul_smul]
    exact (e z).symm.trans ((congrArg (fun a ↦ a • v) hz).trans (e y))

end Hom

end ANNS.ChapterII.LocalDeRham.Rect
