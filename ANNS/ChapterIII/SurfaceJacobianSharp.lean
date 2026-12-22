module

public import ANNS.ChapterIII.SurfaceJacobianEuler

/-! # ANNS III.2.71–72. The exact Jacobian order and a derivative transverse to a prime -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent.Curve

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
open scoped ENat
open IsLocalRing
variable {A B : Type} [CommRing A] [CommRing B] {α : ℂ →+* A} {β : ℂ →+* B}
    {f : A →+* B} {x y a b z : A} {s t w : B} {m n k : ℕ}
variable [IsLocalRing A] [IsLocalRing B]

/-- The local ring admits two parameters and derivations dual to them. -/
def HasFrame (α : ℂ →+* A) : Prop :=
  ∃ x y, maximalIdeal A = Ideal.span {x,y} ∧ Nonempty (Partials α x y)

theorem Exact.derivative (ha : Exact a (n+1)) (hf : HasFrame α) :
    ∃ d : FieldDer α, d a ∉ maximalIdeal A ^ (n+1) := by
  by_contra! h
  obtain ⟨u,v,he,⟨d⟩⟩ := hf
  have hd := d.homogeneous (n := n+1) (a := a) (by rw [← he]; exact ha.mem)
  rw [← he] at hd
  have hu : u ∈ maximalIdeal A := by rw [he]; exact Ideal.subset_span (by simp)
  have hv : v ∈ maximalIdeal A := by rw [he]; exact Ideal.subset_span (by simp)
  have hn : d.euler a ∈ maximalIdeal A ^ (n+1+1) := by
    rw [pow_succ']
    exact Ideal.add_mem _ (Ideal.mul_mem_mul hu (h d.dx)) (Ideal.mul_mem_mul hv (h d.dy))
  have hm := (maximalIdeal A ^ (n+1+1)).sub_mem hn hd
  rw [sub_sub_cancel,mul_comm] at hm
  exact ha.next (cancel_unit (cast_unit α n) hm)

theorem Exact.jac_order (ha : Exact a (n+1)) (hf : HasFrame α) :
    HasOrder (jac α a) n := by
  obtain ⟨d,hd⟩ := ha.derivative hf
  exact ⟨jac_estimate _ ha.mem,fun e => hd (e (differential d a))⟩

theorem derivative_not_dvd [IsNoetherianRing A] (hf : HasFrame α)
    (hn : a ≠ 0) (ha : ¬ IsUnit a) : ∃ d : FieldDer α, ¬ a ∣ d a := by
  obtain ⟨n,h⟩ := exact_order hn ha
  obtain ⟨d,hd⟩ := h.derivative hf
  exact ⟨d,fun he => hd ((Ideal.span_singleton_le_iff_mem _).mpr h.mem
    (Ideal.mem_span_singleton.mpr he))⟩

theorem jac_unit_iff (hf : HasFrame α) (ha : a ∈ maximalIdeal A) :
    jac α a = ⊤ ↔ a ∉ maximalIdeal A ^ 2 := by
  constructor
  · intro he ha'
    have hl := jac_estimate (n := 1) α ha'
    rw [he,pow_one] at hl
    exact (maximalIdeal.isMaximal A).ne_top (top_unique hl)
  intro hn
  have h : Exact a (0+1) := ⟨by rwa [zero_add,pow_one],hn⟩
  by_contra he
  exact (h.jac_order hf).sharp (by rw [zero_add,pow_one]; exact le_maximalIdeal he)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent.Curve
