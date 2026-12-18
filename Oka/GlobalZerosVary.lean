module

public import Oka.GlobalZerosLocal

/-! Interpolation with nonconstant germs, even at singular points. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.GlobalZeros
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing Stein.Thickening _root_.Oka.Grauert.Nullstellensatz
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {U V W : Opens Y} {p : Y} {E : Set Y}

variable (b : Atlas B) (H : IsStein B)
include b H

theorem variation (hp : p ∈ limitPoints Y) (v : ℂ) :
    ∃ (a : stalk B.R p) (k : ℕ), ∀ z : stalk B.R p, z - a ∈ maximal (unthick B) p ^ k →
      StalkRing.eval (unthick B) p z = v ∧ z - global B.R p (b.scalars v) ≠ 0 := by
  let D := unthick B
  let _ := StalkRing.ring D p
  obtain ⟨x,hx,ne⟩ := nonzero b H hp
  obtain ⟨k,hk⟩ := detect_local D b p ⊥ x
  let t := global B.R p (b.scalars v)
  refine ⟨x+t,k+1,fun z hz => ⟨?_,?_⟩⟩
  · have e := Ideal.pow_le_pow_right (I := maximal D p) (Nat.succ_le_succ (Nat.zero_le k)) hz
    rw [pow_one,mem_maximal,map_sub,sub_eq_zero,map_add] at e
    exact e.trans (by rw [show StalkRing.eval D p x = 0 from hx,zero_add]; exact scalar_value b p v)
  · intro h
    have he : z - t - x ∈ maximal D p ^ k := by
      rw [sub_sub,add_comm t]
      exact Ideal.pow_le_pow_right (Nat.le_succ _) hz
    apply ne
    have q := hk _ he 1 (by rw [show z - t = 0 from h,pow_one]; exact Ideal.zero_mem _)
    rwa [pow_one,Ideal.mem_bot] at q

variable [T2Space Y] [LocallyCompactSpace Y] [SigmaCompactSpace Y]

theorem vary (d : Remmert.Isolated E) (e : E ⊆ limitPoints Y) (v : E → ℂ) :
    ∃ h : B.Global, ∀ y : E, B.val h y.val = v y ∧
      global B.R y.val h - global B.R y.val (b.scalars (v y)) ≠ 0 := by
  choose a k hk using fun y : E => variation b H (e y.property) (v y)
  obtain ⟨h,hh⟩ := interpolate (unthick B) b b.scalars d k H H.structure_coherent a
  refine ⟨h,fun y => ?_⟩
  obtain ⟨l,r⟩ := hk y _ (hh y)
  rw [eval_global] at l
  exact ⟨l,r⟩

theorem numbered (r : ℕ → Y) (hr : Function.Injective r)
    (d : Remmert.Isolated (range r)) (e : ∀ n, r n ∈ limitPoints Y) :
    ∃ h : B.Global, ∀ n : ℕ, B.val h (r n) = n ∧
      global B.R (r n) h - global B.R (r n) (b.scalars n) ≠ 0 := by
  let u := Equiv.ofInjective r hr
  obtain ⟨h,hh⟩ := vary b H d (by rintro _ ⟨n,rfl⟩; exact e n) (fun y => ↑(u.symm y))
  refine ⟨h,fun n => ?_⟩
  have a := hh (u n)
  rw [u.symm_apply_apply] at a
  exact a
end Oka.Grauert.GlobalZeros
