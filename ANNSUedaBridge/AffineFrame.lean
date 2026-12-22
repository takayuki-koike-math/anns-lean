module

public import ANNSUedaBridge.AffineCoordinates
public import ANNS.ChapterIII.PureCharts

/-! # ANNS V.4.10. Centered coordinate windows on the base curve. -/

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

variable {D : Bundle A B J} {p : Gauge D} {x t : X} {y : Y}
namespace Gauge

structure Frame (p : Gauge D) (x : X) where
  P : Patch p
  V : Opens X
  mem : x ∈ V
  inside : V ≤ P.V
  Z : X → ℂ
  back : ℂ → X
  zero : Z x = 0
  good : ∀ t ∈ V, A.Good Z t
  undo : ∀ t ∈ V, back (Z t) = t
  inv : ∀ t ∈ V, line.RegularAt A back (Z t)

theorem frame (p : Gauge D) (b : A.Pure 1) (x : X) : Nonempty (Frame p x) := by
  obtain ⟨P,hp⟩ := p.patches x
  let a := b.coord x
  let Z := fun t => a t 0 - a x 0
  let s : ℂ → H 1 := fun u _ => u + a x 0
  have h (t) : s (Z t) = a t := by
    funext i
    exact (sub_add_cancel _ _).trans (congrArg (a t) (Subsingleton.elim 0 i))
  have hr (u : ℂ) : line.RegularAt (plain 1) s u :=
    regular_plain.mpr (good_pi.mpr fun _ => line_good.mpr (analyticAt_id.add analyticAt_const))
  refine ⟨⟨P,P.V ⊓ ⟨a.source,a.open_source⟩,⟨hp,b.mem x⟩,inf_le_left,Z,a.symm ∘ s,
    sub_self _,?_,?_,?_⟩⟩
  · intro t ht
    have hg : A.Good a t := good_chart (b.admitted x) ht.2
    exact ((good_pi.mp hg) 0).subtract
      (show A.Good (fun _ => a x 0) t from analyticAt_const)
  · intro t ht
    rw [comp_apply,h,a.left_inv ht.2]
  intro t ht
  have he : s (Z t) ∈ a.target := by rw [h];exact a.map_source ht.2
  exact (inverse_regular (b.admitted x) he).comp (hr _)

namespace Frame
variable (S : Frame p x)

def F (t : X) := S.P.f t - S.P.f x
def c (t : X) := S.P.g t + conj (S.P.f x)
def W (y : Y) := D.w S.P.i y + S.c (D.π y)
def restore (a : H 2) := D.put S.P.i (S.back (a 0)) (a 1 - S.c (S.back (a 0)))

theorem here (ht : t ∈ S.V) : t ∈ D.U S.P.i := S.P.inside (S.inside ht)
theorem good_F (ht : t ∈ S.V) : A.Good S.F t :=
  (S.P.good _ (S.inside ht)).subtract (show A.Good (fun _ => S.P.f x) t from analyticAt_const)
theorem good_c (ht : t ∈ S.V) : A.Good S.c t :=
  (S.P.lift _ (S.inside ht)).add (show A.Good (fun _ => conj (S.P.f x)) t from analyticAt_const)
theorem good_W (hy : D.π y ∈ S.V) : B.Good S.W y :=
  (D.good _ _ (S.here hy)).add ((S.good_c hy).comp (D.reg y))
theorem split (hy : D.π y ∈ S.V) : p.q S.P.i y = S.W y + conj (S.F (D.π y)) := by
  rw [q,W,c,F,S.P.split _ (S.inside hy),map_sub]
  ring

end Frame
end Gauge

end
end ANNS.ChapterV.Affine
