module

public import ANNS.ChapterII.SingularEdgeAxis
public import ANNS.ChapterII.CechComparisonKernel

/-! # ANNS II.3.81. A map out of Čech cohomology without connectedness assumptions. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.TopologicalComparison.SingularEdge

universe u

open scoped Simplicial
open Integral.CechSimplicial Integral.FirstQuadrant
open Comparison
attribute [local instance] OrderedCech.has_ext
variable {X Y Z : TopCat.{u}} {ι κ τ : Type u}
    {U : ι → Opens X} {V : κ → Opens Y} {W : τ → Opens Z}
    {G F : Type u} [AddCommGroup G] [AddCommGroup F] {m n p q : ℕ}


theorem sub_closed {P : AbSheaf X} {a b : A P U m} (ha : d P U m a = 0)
    (hb : d P U m b = 0) : d P U m (a-b) = 0 := by
  rw [map_sub,ha,hb,sub_self]

section Lift

variable {P : AbSheaf X} {B : Type*} [AddCommGroup B]
    (v : ∀ a : A P U m, d P U m a = 0 → B)
    (hs : ∀ (a b : A P U m) (ha : d P U m a = 0) (hb : d P U m b = 0),
      v (a-b) (sub_closed ha hb) = v a ha - v b hb)
    (hz : ∀ (a : A P U m) (ha : d P U m a = 0), cl a ha = 0 → v a ha = 0)

def value (x : Hc P U m) : B :=
  v (cl_surj x).choose (cl_surj x).choose_spec.choose

include hs hz in
theorem value_cl (a : A P U m) (ha : d P U m a = 0) : value v (cl a ha) = v a ha := by
  let b := (cl_surj (cl a ha)).choose
  have hb := (cl_surj (cl a ha)).choose_spec.choose
  have e : cl b hb = cl a ha := (cl_surj (cl a ha)).choose_spec.choose_spec
  exact sub_eq_zero.mp ((hs b a hb ha).symm.trans
    (hz _ _ ((cl_sub b a hb ha).trans (sub_eq_zero.mpr e))))

def descend : Hc P U m →+ B :=
  AddMonoidHom.mk' (value v) (by
    have h (x y : Hc P U m) : value v (x-y) = value v x - value v y := by
      obtain ⟨a,ha,rfl⟩ := cl_surj x
      obtain ⟨b,hb,rfl⟩ := cl_surj y
      rw [← cl_sub,value_cl v hs hz,value_cl v hs hz,value_cl v hs hz,hs]
    intro x y
    apply sub_eq_iff_eq_add.mp
    rw [← h, add_sub_cancel_right])

end Lift

theorem axis_diagonal (a : A (GX X G) U m) :
    axis U G m a ∈ diagonal (Terms (patches U) G) m := by
  change single (Terms (patches U) G) m 0 (embed U G m a) ∈ diagonal (Terms (patches U) G) m
  simpa only [Nat.cast_zero,add_zero] using single_diagonal (Terms (patches U) G) m 0 (embed U G m a)

def cycle (a : A (GX X G) U m) (ha : d (GX X G) U m a = 0) : TC (patches U) G m :=
  ⟨axis U G m a,axis_diagonal a,by
    change (K U G).d (axis U G m a) = 0
    rw [axis_d,ha,map_zero]⟩

def entry (a : A (GX X G) U m) (ha : d (GX X G) U m a = 0) :=
  cls (patches U) G m (cycle a ha)

theorem entry_sub (a b : A (GX X G) U m) (ha : d (GX X G) U m a = 0)
    (hb : d (GX X G) U m b = 0) :
    entry (a-b) (by rw [map_sub,ha,hb,sub_self]) = entry a ha - entry b hb := by
  unfold entry
  rw [← map_sub]
  exact congrArg (cls (patches U) G m) (Subtype.ext (map_sub (axis U G m) a b))

theorem entry_zero (hu : iSup U = ⊤) (a : A (GX X G) U m) (ha : d (GX X G) U m a = 0)
    (e : cl a ha = 0) : entry a ha = 0 := by
  cases m with
  | zero =>
    have he := cl_zero_degree hu a ha e
    have h : cycle a ha = 0 := Subtype.ext (by
      change axis U G 0 a = 0
      rw [he,map_zero])
    rw [entry,h,map_zero]
  | succ m =>
    obtain ⟨b,hb⟩ := (cl_zero_iff _ _).mp e
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    refine ⟨⟨axis U G m b,?_⟩,Subtype.ext ?_⟩
    · change axis U G m b ∈ diagonal (Terms (patches U) G) ((↑(m+1 : ℕ) : ℤ)-1)
      rw [Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
      exact axis_diagonal b
    · change (K U G).d (axis U G m b) = axis U G (m+1) a
      rw [axis_d,hb]

def fromCover (hu : iSup U = ⊤) (G : Type u) [AddCommGroup G] (m : ℕ) :
    Hc (GX X G) U m →+ Total (patches U) G m :=
  descend entry entry_sub (entry_zero hu)

theorem fromCover_cl (hu : iSup U = ⊤) (a : A (GX X G) U m) (ha : d (GX X G) U m a = 0) :
    fromCover hu G m (cl a ha) = entry a ha :=
  value_cl entry entry_sub (entry_zero hu) a ha

end ANNS.ChapterII.OrderedCech.TopologicalComparison.SingularEdge
