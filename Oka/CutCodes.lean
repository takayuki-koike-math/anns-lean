module

public import Oka.CutScalarSpace

/-! Compatible coefficients form a real submodule. Restriction and scalar action are given by explicit operations on representatives. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Cut
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf Montel
variable {X : Type} [TopologicalSpace X] {A : Functions X} {M : SheafOfModules.{0} A.R}
variable {U L V : Opens X} {I J : Type} [Fintype I] [Fintype J]
namespace Charts
variable [Context A]

omit [Fintype I] in
theorem row_smul (r : ℝ) (x : Row A.R I U) : r • x = ground A U r • x :=
  funext fun _ => Context.real U r _

variable (C : Charts A M)

def code (U : Opens X) : Submodule ℝ (C.Rows U) where
  carrier := {x | C.consistent x}
  zero_mem' := by
    apply (C.matched _).mpr
    exact ⟨0,fun i => by simp [lin]⟩
  add_mem' := by
    intro x y hx hy
    obtain ⟨a,ha⟩ := (C.matched _).mp hx
    obtain ⟨b,hb⟩ := (C.matched _).mp hy
    exact (C.matched _).mpr ⟨a+b,fun i => by rw [Pi.add_apply,lin_add,ha,hb]; exact (map_add (rest M _) _ _).symm⟩
  smul_mem' := by
    intro r x hx
    obtain ⟨a,ha⟩ := (C.matched _).mp hx
    apply (C.matched _).mpr
    refine ⟨ground A U r • a,fun i => ?_⟩
    rw [rst_smul,res_ground,← ha]
    exact (congrArg (lin _ _) (row_smul r _)).trans (lin_smul _ _ _ _)

def unpack (x : C.code U) : Sec M U := ((C.matched _).mp x.property).choose

theorem unpack_eq (x : C.code U) : C.Matches x.val (C.unpack x) :=
  ((C.matched _).mp x.property).choose_spec

def project (U : Opens X) : C.code U →ₗ[ℝ] Sec M U where
  toFun := C.unpack
  map_add' x y := by
    apply C.unique (C.unpack_eq _)
    intro i
    change lin _ _ (x.val i + y.val i) = _
    rw [lin_add,C.unpack_eq,C.unpack_eq]
    exact (map_add (rest M _) _ _).symm
  map_smul' r x := by
    apply C.unique (C.unpack_eq _)
    intro i
    change _ = rst M _ (ground A U r • C.unpack x)
    rw [rst_smul,res_ground,← C.unpack_eq]
    exact (congrArg (lin _ _) (row_smul r _)).trans (lin_smul _ _ _ _)

theorem onto_project (U : Opens X) : Function.Surjective (C.project U) := by
  intro s
  choose x hx using fun i : C.ix U => C.onto i.val (rst M i.property s)
  let v : C.code U := ⟨x,(C.matched _).mpr ⟨s,hx⟩⟩
  exact ⟨v,C.unique (C.unpack_eq v) hx⟩

def sub (k : V ≤ U) (x : C.code U) : C.code V :=
  ⟨fun i => x.val ⟨i.val,i.property.trans k⟩,(C.matched _).mpr
    ⟨rst M k (C.unpack x),fun i => by
      rw [rst_rst]
      exact C.unpack_eq x ⟨i.val,i.property.trans k⟩⟩⟩

theorem sub_eq (k : V ≤ U) (x : C.code U) :
    C.project V (C.sub k x) = rst M k (C.project U x) := by
  apply C.unique (C.unpack_eq _)
  intro i
  rw [rst_rst]
  exact C.unpack_eq x ⟨i.val,i.property.trans k⟩

def mult (a : Coeff A.R U) (x : C.code U) : C.code U :=
  ⟨fun i => ρ A.R i.property a • x.val i,(C.matched _).mpr
    ⟨a • C.unpack x,fun i => by rw [lin_smul,C.unpack_eq,rst_smul]⟩⟩

theorem mult_eq (a : Coeff A.R U) (x : C.code U) :
    C.project U (C.mult a x) = a • C.project U x := by
  apply C.unique (C.unpack_eq _)
  intro i
  change lin _ _ (ρ A.R i.property a • x.val i) = _
  rw [lin_smul,C.unpack_eq,rst_smul]
  rfl

end Charts

end Oka.Grauert.Cut
