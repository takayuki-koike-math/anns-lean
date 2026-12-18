module

public import Oka.FlatConeModulo

/-! Cohomology classes of rows in a finite comparison over a quotient ring. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Perfect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
variable {R : Type} [CommRing R] {I J K L : Type}
variable {C E : Cochains R} {j : ℕ} {P : Ideal R} {t : R}
variable {F : Block C j I J} {G : Block C (j+1) J K} {H : Block C (j+2) K L}
variable {k T U : Type} [Field k] [AddCommGroup T] [Module k T] [AddCommGroup U] [Module k U]
variable {c : k →+* R} {D : Classes C j c T} {W : Classes E j c U}
variable {e : Arrow C E} {f : T →ₗ[k] U}

def Ready.value (r : Ready P C (j+1) G) (D : Classes C j c T) (x : J → R)
    (h : Inside P (G.out x)) : T :=
  D.cl ⟨G.lift x,r.cycle h⟩

theorem Ready.onto (r : Ready P C (j+1) G) (D : Classes C j c T) (z : T) :
    ∃ (a : J → R) (h : Inside P (G.out a)), r.value D a h = z := by
  obtain ⟨x,rfl⟩ := D.onto z
  obtain ⟨a,y,e,h⟩ := r.represent x.val x.property
  refine ⟨a,h,?_⟩
  rw [Ready.value,eq_comm,← sub_eq_zero,← map_sub,D.exact]
  refine ⟨y,?_⟩
  change C.d j y = x.val - G.lift a
  rw [e,add_sub_cancel_right]
  rfl

theorem Ready.null (r : Ready P C (j+1) G) (s : Step P F G) (D : Classes C j c T)
    (a : J → R) (ha : Inside P (G.out a)) :
    r.value D a ha = 0 ↔ ∃ x, Inside P (a - F.out x) :=
  (D.exact _).trans (s.boundary r.kills ha)

theorem Ready.equal (r : Ready P C (j+1) G) (s : Step P F G) (D : Classes C j c T)
    (a b : J → R) (ha : Inside P (G.out a)) (hb : Inside P (G.out b)) :
    r.value D a ha = r.value D b hb ↔ ∃ x, Inside P ((a-b) - F.out x) := by
  have h : Inside P (G.out (a-b)) := by rw [map_sub]; exact ha.sub hb
  rw [Ready.value,Ready.value,← sub_eq_zero,← map_sub,D.exact]
  change (∃ x, C.d j x = G.lift a - G.lift b) ↔ _
  rw [← map_sub,s.boundary r.kills h]
end Oka.Grauert.Perfect
