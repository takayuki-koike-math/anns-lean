module

public import ANNSUedaBridge.AffinePresentation

/-! # ANNS V.4.10. Holomorphic change of frame with its explicit inverse. -/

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

namespace Presentation
variable (D : Presentation B J L) (d : L.data.Display)

def radius (i : J) := D.U i ⊓ d.base
def forward (i : J) (y : Y) : X × ℂ :=
  (D.π y,coeff (L := L) d (D.d i) (D.π y) * D.w i y)
def inverse (i : J) (p : X × ℂ) :=
  D.put i (p.1,coeff (L := L) (D.d i) d p.1 * p.2)

theorem forward_good (hy : D.π y ∈ D.radius d i) :
    B.Good (fun z => (D.forward d i z).2) y :=
  (((d.coefficient_good (D.d i) 0 0 hy.2 (D.within i hy.1)).comp
    (D.reg y))).smul (D.good i y hy.1)

theorem inverse_good {p : X × ℂ} (hx : p.1 ∈ D.radius d i) :
    (A.prod line).RegularAt B (D.inverse d i) p := by
  have h := ((D.d i).coefficient_good d 0 0 (D.within i hx.1) hx.2).comp
    (F := Prod.fst) (Atlas.fst A line p)
  have hg := h.smul (line_iff.mp (Atlas.snd A line p))
  let f := fun t : X × ℂ => (t.1,coeff (L := L) (D.d i) d t.1 * t.2)
  have hm : (A.prod line).RegularAt (A.prod line) f p :=
    (Atlas.fst A line p).pair (line_iff.mpr hg)
  exact (D.inv _ _ _ hx.1).comp (F := f) hm

def chart (i : J) : OpenPartialHomeomorph Y (X × ℂ) where
  toFun := D.forward d i
  invFun := D.inverse d i
  source := D.π ⁻¹' (D.radius d i : Set X)
  target := (D.radius d i : Set X) ×ˢ univ
  map_source' := fun _ h => ⟨h,trivial⟩
  map_target' := by
    rintro ⟨x,w⟩ ⟨hx,_⟩
    change x ∈ D.radius d i at hx
    change D.π (D.put i (x,coeff (L := L) (D.d i) d x * w)) ∈ D.radius d i
    rwa [D.proj _ _ _ hx.1]
  left_inv' := by
    intro y hy
    change D.π y ∈ D.radius d i at hy
    unfold inverse forward
    dsimp only
    rw [← mul_assoc,invert (L := L) _ _ (D.within i hy.1) hy.2,one_mul,D.recover _ y hy.1]
  right_inv' := by
    rintro ⟨x,w⟩ ⟨hx,_⟩
    change x ∈ D.radius d i at hx
    unfold inverse forward
    dsimp only
    rw [D.proj _ _ _ hx.1,D.coord _ _ _ hx.1,← mul_assoc,
      invert (L := L) _ _ hx.2 (D.within _ hx.1),one_mul]
  open_source := (D.radius d i).isOpen.preimage D.reg.continuous
  open_target := (D.radius d i).isOpen.prod isOpen_univ
  continuousOn_toFun := fun y h => (D.reg.continuous.continuousAt.prodMk
    (D.forward_good d (i := i) h).continuousAt).continuousWithinAt
  continuousOn_invFun := fun _ h => (D.inverse_good d (i := i) h.1).1.continuousWithinAt

end Presentation

end
end ANNS.ChapterV.Affine
