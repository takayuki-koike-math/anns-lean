module

public import Oka.CutAmbient

/-! The quotient map from compatible entire representatives to the scalar sections and its pointwise formulas. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Cut
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf Montel
variable {X : Type} [TopologicalSpace X] {A : Functions X} {M : SheafOfModules.{0} A.R}
variable {U W L : Opens X} {I : Type} [Fintype I]
open scoped Entire Charts
namespace Ambient
variable (C : Ambient A U)



include C in
theorem constant (r : ℝ) : ∃ a : Coeff A.R U, ∀ x : U, A.ev x a = (r : ℂ) := by
  obtain ⟨a,ha⟩ := C.glue (fun _ => Entire.constant r) (fun _ _ _ _ _ => rfl)
  refine ⟨a,fun x => ?_⟩
  obtain ⟨i,hi⟩ := C.cover x x.property
  exact (ha i ⟨x.val,hi⟩).symm

def ground : ℝ →+* Coeff A.R U where
  toFun r := (C.constant r).choose
  map_zero' := A.ext fun x => by rw [(C.constant _).choose_spec,map_zero,Complex.ofReal_zero]
  map_one' := A.ext fun x => by rw [(C.constant _).choose_spec,map_one,Complex.ofReal_one]
  map_add' r t := A.ext fun x => by
    rw [map_add,(C.constant _).choose_spec,(C.constant _).choose_spec,
      (C.constant _).choose_spec,Complex.ofReal_add]
  map_mul' r t := A.ext fun x => by
    rw [map_mul,(C.constant _).choose_spec,(C.constant _).choose_spec,
      (C.constant _).choose_spec,Complex.ofReal_mul]

theorem ev_ground (x : U) (r : ℝ) : A.ev x (C.ground r) = r :=
  (C.constant r).choose_spec x

theorem scalar (r : ℝ) (z : C.E) (b : C.B) (x : C.W b) :
    C.atPoint b x ((r • z) b) = (r : ℂ) * C.atPoint b x (z b) := by
  change C.atPoint b x (Compact.scalar (Poly.smooth (Entire.domain (C.D b).V)) _ r * _) = _
  rw [map_mul]
  exact congrArg (· * _) (Compact.ev_scalar _ r _)

def code : Submodule ℝ C.E where
  carrier := {z | ∃ a, C.matchesAt z a}
  zero_mem' := ⟨0,fun _ _ => by simp⟩
  add_mem' := by
    rintro x y ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨a+b,fun i z => by rw [Pi.add_apply,map_add,map_add,ha i,hb i]⟩
  smul_mem' := by
    rintro r x ⟨a,ha⟩
    exact ⟨C.ground r * a,fun i z => by rw [C.scalar,map_mul,C.ev_ground,ha i]⟩

abbrev real : Module ℝ (Coeff A.R U) := Module.compHom _ C.ground

def project : let _ := C.real; C.code →ₗ[ℝ] Coeff A.R U := by
  let _ := C.real
  let f (z : C.code) := (show ∃ a, C.matchesAt z.val a from z.property).choose
  have e (z : C.code) : C.matchesAt z.val (f z) :=
    (show ∃ a, C.matchesAt z.val a from z.property).choose_spec
  refine ⟨⟨f,fun x y => C.unique (e _) ?_⟩,fun r x => C.unique (e _) ?_⟩
  · intro i z
    change C.atPoint i z (x.val i + y.val i) = _
    rw [map_add,map_add,e x i,e y i]
  · intro i z
    change C.atPoint i z ((r • x.val) i) = A.ev _ (C.ground r * f x)
    rw [C.scalar,map_mul,C.ev_ground,e x i]

theorem project_eq (z : C.code) : C.matchesAt z.val (C.project z) :=
  (show ∃ a, C.matchesAt z.val a from z.property).choose_spec

theorem onto : Function.Surjective C.project := by
  intro a
  obtain ⟨z,hz⟩ := C.exists_rep a
  exact ⟨⟨z,a,hz⟩,C.unique (C.project_eq _) hz⟩

def prod (x y : C.code) : C.code :=
  ⟨fun i => x.val i * y.val i,C.project x * C.project y,fun i z =>
    by rw [map_mul,map_mul,C.project_eq x i,C.project_eq y i]⟩

theorem prod_eq (x y : C.code) : C.project (C.prod x y) = C.project x * C.project y :=
  C.unique (C.project_eq _) (fun i z => by
    change C.atPoint i z (x.val i * y.val i) = _
    rw [map_mul,map_mul,C.project_eq x i,C.project_eq y i])

end Ambient

end Oka.Grauert.Cut
