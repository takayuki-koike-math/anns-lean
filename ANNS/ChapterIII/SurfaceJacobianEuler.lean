module

public import ANNS.ChapterIII.SurfaceJacobianEstimate

/-! # ANNS III.2.71–72. Euler congruence for an arbitrary local equation -/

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

/-- Two derivations dual to the chosen local coordinates. -/
structure Partials (α : ℂ →+* A) (x y : A) where
  dx : FieldDer α
  dy : FieldDer α
  xx : dx x = 1
  xy : dx y = 0
  yx : dy x = 0
  yy : dy y = 1

namespace Partials

variable (d : Partials α x y)

def euler (z : A) : A := x * d.dx z + y * d.dy z

theorem euler_add (a b : A) : d.euler (a+b) = d.euler a + d.euler b := by
  simp only [euler,FieldDer.add]
  ring

theorem euler_mul (a b : A) : d.euler (a*b) = a * d.euler b + b * d.euler a := by
  simp only [euler,FieldDer.mul]
  ring

theorem linear (h : a ∈ Ideal.span {x,y}) :
    d.euler a - a ∈ Ideal.span {x,y} ^ 2 := by
  obtain ⟨u,v,rfl⟩ := Ideal.mem_span_pair.mp h
  have hx : x ∈ Ideal.span {x,y} := Ideal.subset_span (by simp)
  have hy : y ∈ Ideal.span {x,y} := Ideal.subset_span (by simp)
  have hmem (w : A) : d.euler w ∈ Ideal.span {x,y} :=
    Ideal.add_mem _ (Ideal.mul_mem_right _ _ hx) (Ideal.mul_mem_right _ _ hy)
  have he : d.euler (u*x+v*y) - (u*x+v*y) = x * d.euler u + y * d.euler v := by
    rw [euler_add,euler_mul,euler_mul]
    simp only [euler,d.xx,d.xy,d.yx,d.yy]
    ring
  rw [he,pow_two]
  exact Ideal.add_mem _ (Ideal.mul_mem_mul hx (hmem u)) (Ideal.mul_mem_mul hy (hmem v))

theorem homogeneous (h : a ∈ Ideal.span {x,y} ^ n) :
    d.euler a - (n : A) * a ∈ Ideal.span {x,y} ^ (n + 1) := by
  let P := Ideal.span {x,y}
  induction n generalizing a with
  | zero =>
    rw [Nat.cast_zero,zero_mul,sub_zero,zero_add,pow_one]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
      (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
  | succ n ih =>
    rw [pow_succ'] at h
    refine Submodule.smul_induction_on (I := P) (N := P ^ n)
      (p := fun z => d.euler z - ((n + 1 : ℕ) : A) * z ∈ P ^ (n + 1 + 1)) h ?_ ?_
    · intro u hu v hv
      have he : d.euler (u*v) - ((n + 1 : ℕ) : A) * (u*v) =
          u * (d.euler v - (n : A) * v) + v * (d.euler u - u) := by
        rw [euler_mul,Nat.cast_add,Nat.cast_one]
        ring
      change d.euler (u*v) - ((n + 1 : ℕ) : A) * (u*v) ∈ _
      rw [he]
      apply Ideal.add_mem
      · rw [pow_succ']
        exact Ideal.mul_mem_mul hu (ih hv)
      · rw [show n+1+1 = n+2 from rfl,pow_add]
        exact Ideal.mul_mem_mul hv (d.linear hu)
    intro u v hu hv
    rw [euler_add,mul_add,add_sub_add_comm]
    exact Ideal.add_mem _ hu hv

end Partials

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent.Curve
