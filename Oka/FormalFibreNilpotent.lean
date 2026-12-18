module

public import Oka.FormalFibreExtension

/-! When a power kills the coefficient module, all sufficiently deep transitions are isomorphisms. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FormalFibre
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Horseshoe
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y} {V W U : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g)
variable {M N : SheafOfModules.{0} R} {L : SheafOfModules.{0} S}
open Cartan Parameter ComplexStalk
variable (M) (z : Coeff S ⊤) (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
open OnFibre
variable [T2Space X] [T1Space Y]
variable (a : Atlas A) (hp : ZeroOnlyAt D z p)


def fromStalk (n : ℕ) :
    G c (Parameter.image u M q) p →ₗ[ℂ] ↥(level u M z q c p n) :=
  (atLevel u M z q c p a hp n).toLinearMap.comp (morph c p (res u M (z^n) q))

theorem fromStalk_apply (n : ℕ) (x : G c (Parameter.image u M q) p) :
    fromStalk u M z q c p a hp n x = change u M z q c p a hp n (Submodule.Quotient.mk x) :=
  (change_mk u M z q c p a hp n x).symm

theorem fromStalk_commutes (k n : ℕ) (x : G c (Parameter.image u M q) p) :
    restrictions u M z q c p k n (fromStalk u M z q c p a hp (k+n) x) =
      fromStalk u M z q c p a hp n x := by
  rw [fromStalk_apply,change_natural,fromStalk_apply]
  rfl

theorem fromStalk_range (n : ℕ) :
    (fromStalk u M z q c p a hp n).range = (change u M z q c p a hp n).range := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨_,(fromStalk_apply u M z q c p a hp n x).symm⟩
  · rintro ⟨x,rfl⟩
    obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact ⟨x,fromStalk_apply u M z q c p a hp n x⟩

variable {r : ℕ} (hr : times T M (pull u.σ ⊤ (z^r)) = 0)
include hr

omit [T2Space X] [T1Space Y] in
theorem projection_iso {n : ℕ} (hn : r ≤ n) : IsIso (proj u M (z^n)) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hn
  apply cokernel.π_of_zero
  rw [pow_add,map_mul,times_mul,hr,zero_comp]

theorem fromStalk_bijective {n : ℕ} (hn : r ≤ n) :
    Function.Bijective (fromStalk u M z q c p a hp n) := by
  have := projection_iso u M z hr hn
  exact (atLevel u M z q c p a hp n).bijective.comp
    ⟨ComplexStalk.injective c (res u M (z^n) q) p,ComplexStalk.onto c p (res u M (z^n) q)⟩

theorem change_bijective {n : ℕ} (hn : r ≤ n) :
    Function.Bijective (change u M z q c p a hp n) := by
  have e := fromStalk_bijective u M z q c p a hp hr hn
  constructor
  · intro x y h
    obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨y,rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [← fromStalk_apply,← fromStalk_apply] at h
    rw [e.1 h]
  · rw [← LinearMap.range_eq_top,← fromStalk_range,LinearMap.range_eq_top]
    exact e.2

include a hp in
theorem eventually_constant {n : ℕ} (hn : r ≤ n) (k : ℕ) :
    Function.Bijective (restrictions u M z q c p k n) := by
  have e := fromStalk_bijective u M z q c p a hp hr hn
  have l := fromStalk_bijective u M z q c p a hp hr (n := k+n) (by omega)
  constructor
  · intro x y h
    obtain ⟨x,rfl⟩ := l.2 x
    obtain ⟨y,rfl⟩ := l.2 y
    rw [fromStalk_commutes,fromStalk_commutes] at h
    rw [e.1 h]
  · intro x
    obtain ⟨x,rfl⟩ := e.2 x
    exact ⟨_,fromStalk_commutes u M z q c p a hp k n x⟩

end Oka.Grauert.FormalFibre
