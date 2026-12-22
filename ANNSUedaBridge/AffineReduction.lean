module

public import ANNSUedaBridge.AffineReframe

/-! # ANNS V.4.10. Reduction to unitary frames on the same total space. -/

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
variable {D : Presentation B J L}

structure Reduction (D : Presentation B J L) where
  d : X → L.data.Display
  mem : ∀ x, x ∈ (d x).base
  flat : Flat (fun i => (d i).base) (fun i j => coeff (L := L) (d i) (d j))

theorem reduce [CompactSpace X] [T2Space X] (D : Presentation B J L) {b : A.Pure n}
    (g : Fundamental.Metric b) (hg : g.Kahler) (ht : Torsion L) :
    Nonempty D.Reduction := by
  obtain ⟨d,m,f⟩ := frames g hg ht
  exact ⟨d,m,f⟩

namespace Reduction
variable (t : D.Reduction)

def unit : Bundle A B (J × X) where
  π := D.π
  reg := D.reg
  U i := D.radius (t.d i.2) i.1
  cover := by
    apply top_unique
    intro x _
    obtain ⟨j,h⟩ := D.covers x
    exact Opens.mem_iSup.mpr ⟨(j,x),h,t.mem x⟩
  chart i := D.chart (t.d i.2) i.1
  source _ := rfl
  target _ := rfl
  base _ _ _ := rfl
  good i _ h := D.forward_good (t.d i.2) (i := i.1) h
  inv i x w h := D.inverse_good (t.d i.2) (i := i.1) (p := (x,w)) h
  ρ i j := coeff (L := L) (t.d i.2) (t.d j.2)
  flat := by
    obtain ⟨a,b,c⟩ := t.flat
    exact ⟨fun i j x h k => a i.2 j.2 x h.2 k.2,
      fun i j x h k => b i.2 j.2 x h.2 k.2,
      fun i j l x h k u => c i.2 j.2 l.2 x h.2 k.2 u.2⟩
  a i j x := coeff (L := L) (t.d i.2) (D.d i.1) x * D.a i.1 j.1 x
  change := by
    intro i j y hi hj
    change coeff (L := L) (t.d i.2) (D.d i.1) (D.π y) * D.w i.1 y =
      coeff (L := L) (t.d i.2) (t.d j.2) (D.π y) *
      (coeff (L := L) (t.d j.2) (D.d j.1) (D.π y) * D.w j.1 y) + _
    rw [D.change _ _ _ hi.1 hj.1,mul_add,← mul_assoc,
      multiply (L := L) _ _ _ (D.within _ hi.1),← mul_assoc,
      multiply (L := L) _ _ _ hj.2]

theorem section_iff : t.unit.HasSection ↔ D.HasSection := Iff.rfl

theorem read (i : J) (x : X) (y : Y) : t.unit.w (i,x) y =
    coeff (L := L) (t.d x) (D.d i) (D.π y) * D.w i y := rfl

theorem write (h : D.π y ∈ t.unit.U (i,x)) : D.w i y =
    coeff (L := L) (D.d i) (t.d x) (D.π y) * t.unit.w (i,x) y := by
  rw [t.read,← mul_assoc,invert (L := L) _ _ (D.within i h.1) h.2,one_mul]

end Reduction
end Presentation

end
end ANNS.ChapterV.Affine
