module

public import ANNS.ChapterI.CellTransport

/-! # Path weights as based fundamental group homomorphisms
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open Set Function Topology unitInterval
open scoped Classical

namespace ANNS.AlgebraicTopology.Cell


variable {X Y G : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Group G]
    {U V : Set X} {w v : (I → X) → G} {p : I → X} {a b c : I}

variable {x y z : X}

def mid : I := ⟨1/2,by constructor <;> norm_num⟩

theorem seg_fst (p : Path x y) (q : Path y z) : seg (p.trans q) 0 mid = p := by
  funext s
  change (p.trans q) (Icc.convexComb 0 mid s) = p s
  rw [← Path.extend_apply,Path.extend_trans_of_le_half]
  · rw [show 2 * (Icc.convexComb 0 mid s : ℝ) = s by simp [mid];ring,
      Path.extend_apply]
  · simp [mid]
    linarith [s.property.2]

theorem seg_snd (p : Path x y) (q : Path y z) : seg (p.trans q) mid 1 = q := by
  funext s
  change (p.trans q) (Icc.convexComb mid 1 s) = q s
  rw [← Path.extend_apply,Path.extend_trans_of_half_le]
  · rw [show 2 * (Icc.convexComb mid 1 s : ℝ) - 1 = s by simp [mid];ring,
      Path.extend_apply]
  · simp [mid]
    linarith [s.property.1]

namespace FlatOn
variable (hw : FlatOn univ w)
include hw

theorem trans (p : Path x y) (q : Path y z) : w (p.trans q) = w p * w q := by
  have h := hw.cut (p.trans q).continuous (fun _ ↦ trivial) 0 mid 1
  rw [seg_fst,seg_snd,seg_full] at h
  exact h.symm

theorem homotopic {p q : Path x y} (h : p.Homotopic q) : w p = w q := by
  obtain ⟨F⟩ := h
  have hs := hw.square F F.continuous (fun _ ↦ trivial)
  have E : (fun t ↦ F (0,t)) = p := funext F.apply_zero
  have E' : (fun t ↦ F (1,t)) = q := funext F.apply_one
  rw [E,E'] at hs
  simp only [Path.Homotopy.source,Path.Homotopy.target,
    hw.const _ (mem_univ _),one_mul,mul_one] at hs
  exact hs.symm

theorem refl (x : X) : w (Path.refl x) = 1 := hw.const x (mem_univ _)

theorem symm (p : Path x y) : w p.symm = (w p)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← hw.trans,hw.homotopic (Path.Homotopic.symm_trans p),hw.refl]

omit hw in
theorem loop_exists {x : X} (α : Pi1 X x) : ∃ p : Path x x,loopClass p = α := by
  obtain ⟨p,h⟩ := Path.Homotopic.Quotient.mk_surjective α.unop.asHom
  exact ⟨p,congrArg (fun z ↦ MulOpposite.op (FundamentalGroup.fromPath z)) h⟩

def rep (hw : FlatOn univ w) (x : X) : Pi1 X x →* G where
  toFun a := Quotient.lift (fun p : Path x x ↦ w p)
    (fun _ _ h ↦ hw.homotopic h) a.unop.asHom
  map_one' := hw.refl x
  map_mul' a b := by
    obtain ⟨p,rfl⟩ := loop_exists a
    obtain ⟨q,rfl⟩ := loop_exists b
    exact hw.trans p q

theorem rep_loop (p : Path x x) : hw.rep x (loopClass p) = w p := rfl

end FlatOn

end ANNS.AlgebraicTopology.Cell
