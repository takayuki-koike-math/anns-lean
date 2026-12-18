module

public import Oka.ClassChangeOnto
public import Oka.MatrixCutSplit

/-! A split outgoing differential lets us project arbitrary rows to cocycles before taking their classes. -/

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
variable {A : (I → R) →ₗ[R] (J → R)} {B : (J → R) →ₗ[R] (K → R)}
variable [Module R T]
variable (sc : ∀ z : R, ∀ x, D.cl (z • x) = z • D.cl x)

def Classes.linear (D : Classes C j c T)
    (t : ∀ z : R, ∀ x, D.cl (z • x) = z • D.cl x) :
    (C.d (j+1)).ker →ₗ[R] T where
  toFun := D.cl
  map_add' := map_add D.cl
  map_smul' := t

include sc in
theorem Ready.value_map (r : Ready ⊥ C (j+1) G) (t : Split G.out) :
    ∃ L : (J → R) →ₗ[R] T, ∀ x (hx : Inside ⊥ (G.out x)), L x = r.value D x hx := by
  obtain ⟨g,hg⟩ := t
  let p : (J → R) →ₗ[R] (J → R) := LinearMap.id - g.comp G.out
  have h (x) : G.out (p x) = 0 := by
    change G.out (x - g (G.out x)) = 0
    rw [map_sub,hg,sub_self]
  let l := (G.lift.comp p).codRestrict (C.d (j+1)).ker fun x =>
    r.cycle (Inside.bottom.mpr (h x))
  refine ⟨(D.linear sc).comp l,fun x hx => ?_⟩
  apply congrArg D.cl
  apply Subtype.ext
  change G.lift (x - g (G.out x)) = G.lift x
  rw [Inside.bottom.mp hx,map_zero,sub_zero]
end Oka.Grauert.Perfect
