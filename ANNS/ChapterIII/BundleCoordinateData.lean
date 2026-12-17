module

public import ANNS.ChapterIII.BundlePresentation

/-! # ANNS III.2.11–13. Building a holomorphic vector bundle on prescribed fibers -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]

/-- No topology on the total space or the fibers is required as input. -/
structure Coordinates (A : Atlas X) (V : X → Type) [∀ x, AddCommGroup (V x)]
    [∀ x, Module ℂ (V x)] (r : ℕ) where
  I : Type
  U : I → Opens X
  cover : ∀ x, ∃ i, x ∈ U i
  read : I → ∀ x, V x →ₗ[ℂ] H r
  write : I → ∀ x, H r →ₗ[ℂ] V x
  left : ∀ i x, x ∈ U i → Function.LeftInverse (write i x) (read i x)
  right : ∀ i x, x ∈ U i → Function.RightInverse (write i x) (read i x)
  good : ∀ i j x, x ∈ U i → x ∈ U j → ∀ v : H r,
    A.Good (fun z ↦ read j z (write i z v)) x

namespace Coordinates

variable (c : Coordinates A V r)

def pre (i : c.I) : Pretrivialization (H r) (π (H r) V) where
  toFun z := (z.proj,c.read i z.proj z.snd)
  invFun w := ⟨w.1,c.write i w.1 w.2⟩
  source := TotalSpace.proj ⁻¹' (c.U i : Set X)
  target := (c.U i : Set X) ×ˢ univ
  map_source' _ h := ⟨h,mem_univ _⟩
  map_target' _ h := h.1
  left_inv' z h := congrArg (fun v : V z.proj ↦ (⟨z.proj,v⟩ : TotalSpace (H r) V))
    (c.left i _ h z.snd)
  right_inv' w h := Prod.ext rfl (c.right i _ h.1 w.2)
  open_target := (c.U i).isOpen.prod isOpen_univ
  baseSet := c.U i
  open_baseSet := (c.U i).isOpen
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

def change (i j : c.I) (x : X) : H r →L[ℂ] H r :=
  ((c.read j x).comp (c.write i x)).toContinuousLinearMap

theorem change_good (i j : c.I) (hi : x ∈ c.U i) (hj : x ∈ c.U j) :
    A.Good (c.change i j) x := good_columns.mpr fun _ ↦ c.good i j x hi hj _

theorem pre_symm (i : c.I) (hx : x ∈ c.U i) (v : H r) :
    (c.pre i).symm x v = c.write i x v := by
  rw [Pretrivialization.symm_apply _ hx]
  rfl

end Coordinates

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
