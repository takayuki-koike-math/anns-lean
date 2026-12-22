module

public import ANNSUedaBridge.AffineUnitary

/-! # ANNS V.4.10. Raw affine charts with arbitrary holomorphic frames of the associated bundle. -/

@[expose] public section
open Set Filter Function
open scoped Topology ContDiff Classical ComplexConjugate
open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent
open TopologicalSpace ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.ComplexGeometry.Atlas ANNS.ChapterIII.FlatPrimitive
open scoped Manifold
namespace ANNS.ChapterV.Affine
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1950000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 6100
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Atlas X} {B : Atlas Y} {J : Type} {n : ℕ}

open LinearPart
variable {L : HolBundle.Object A 1} {i j : J} {x : X} {y : Y}

/-- A holomorphic affine line bundle with *specified* associated holomorphic
line L. The affine parameters are scalar in arbitrary frames of L. One may
refine any trivializing cover to lie in base coordinate charts. -/
structure Presentation (B : Atlas Y) (J : Type) (L : HolBundle.Object A 1) where
  π : Y → X
  reg : B.Regular A π
  U : J → Opens X
  cover : iSup U = ⊤
  d : J → L.data.Display
  within : ∀ i, U i ≤ (d i).base
  w : J → Y → ℂ
  put : J → X × ℂ → Y
  proj : ∀ i x z, x ∈ U i → π (put i (x,z)) = x
  coord : ∀ i x z, x ∈ U i → w i (put i (x,z)) = z
  recover : ∀ i y, π y ∈ U i → put i (π y,w i y) = y
  good : ∀ i y, π y ∈ U i → B.Good (w i) y
  inv : ∀ i x z, x ∈ U i → (A.prod line).RegularAt B (put i) (x,z)
  a : J → J → X → ℂ
  change : ∀ i j y, π y ∈ U i → π y ∈ U j →
    w i y = coeff (L := L) (d i) (d j) (π y) * w j y + a i j (π y)

namespace Presentation

variable (D : Presentation B J L)

def HasSection : Prop := ∃ σ, A.Regular B σ ∧ RightInverse σ D.π

theorem covers (x : X) : ∃ i, x ∈ D.U i := Opens.mem_iSup.mp (by rw [D.cover];trivial)

theorem translation {x : X} (hi : x ∈ D.U i) (hj : x ∈ D.U j) :
    A.Good (D.a i j) x := by
  let F := fun z : X => (z,(0:ℂ))
  have hr : A.RegularAt (A.prod line) F x :=
    (A.identity x).pair (line_iff.mpr (show A.Good (fun _ => 0) x from analyticAt_const))
  have hg := (D.inv j _ _ hj).comp (F := F) hr
  have h : D.π ((D.put j ∘ F) x) ∈ D.U i := by
    change D.π (D.put j (x,0)) ∈ _
    rwa [D.proj _ _ _ hj]
  apply ((D.good _ _ h).comp (F := D.put j ∘ F) hg).congr
  filter_upwards [(D.U i).isOpen.mem_nhds hi,(D.U j).isOpen.mem_nhds hj] with z hz hw
  change D.w i (D.put j (z,0)) = _
  rw [D.change i j _ (by rwa [D.proj _ _ _ hw]) (by rwa [D.proj _ _ _ hw]),
    D.proj _ _ _ hw,D.coord _ _ _ hw,mul_zero,zero_add]

theorem mixed (d : L.data.Display) (hi : D.π y ∈ D.U i) (hj : D.π y ∈ D.U j)
    (hd : D.π y ∈ d.base) :
    D.w i y = coeff (L := L) (D.d i) d (D.π y) *
      (coeff (L := L) d (D.d j) (D.π y) * D.w j y) + D.a i j (D.π y) := by
  rw [← mul_assoc,multiply (L := L) _ _ _ hd,D.change _ _ _ hi hj]

end Presentation

end
end ANNS.ChapterV.Affine
