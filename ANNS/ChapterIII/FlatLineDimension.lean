module

public import ANNS.ChapterIII.FlatLineTrivial

/-! # ANNS III.2.197. Complex linear evaluation and the zero-or-one dimension test -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.FlatLine

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Filter Set
open scoped Topology
open Descent Descent.Frame Potentials Plurisubharmonic Plurisubharmonic.Space Plurisubharmonic.Poles
variable {X : LocRingSpC} {U V W : Opens X.space} {M : Modules.Mod X.space.toRingedSpace}
variable (b : Framing M)

abbrev scalar (M : Modules.Mod X.space.toRingedSpace) : Module ℂ (H0 M) :=
  Module.compHom _ X.scalar

attribute [local instance] scalar

theorem one_ne_zero [Nonempty X.space] :
    (1 : R X.space.toRingedSpace ⊤) ≠ 0 := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X.space)
  intro he
  have e := congrArg (X.value (U:=⊤) ⟨x,trivial⟩) he
  rw [map_one,map_zero] at e
  exact _root_.one_ne_zero e

theorem has_section [Nonempty X.space] (h : cl b = 0) :
    ∃ s : H0 M, s ≠ 0 := by
  obtain ⟨a⟩ := (class_zero b).mp h
  let one : sec (structureLine X) ⊤ := (1 : R X.space.toRingedSpace ⊤)
  refine ⟨a.hom.val.app (op ⊤) one,fun e => one_ne_zero (X:=X) ?_⟩
  change one = 0
  have k := congrArg (fun f : structureLine X ⟶ structureLine X => f.val.app (op ⊤) one) a.hom_inv_id
  change a.inv.val.app (op ⊤) (a.hom.val.app (op ⊤) one) = one at k
  rw [e,map_zero] at k
  exact k.symm

def evaluation (i : b.I) (p : b.family i) : H0 M →ₗ[ℂ] ℂ where
  toFun s := X.value p (localValue b s i)
  map_add' s t := by rw [localValue,res_add,map_add,map_add]; rfl
  map_smul' z s := by
    change X.value p (val (b.frame i) le_rfl (resM le_top (X.scalar z • s))) =
      z * X.value p (localValue b s i)
    rw [res_smul,map_smul,smul_eq_mul,map_mul]
    exact congrArg (fun c => c * X.value p (localValue b s i)) (X.value_const p z)

variable [CompactSpace X.space] [ConnectedSpace X.space]
variable (h : IsComplexSpace X) (r : Reduced X) (d : Unitary b)

include h r d

theorem evaluation_injective (i : b.I) (p : b.family i) :
    Function.Injective (evaluation b i p) := by
  apply LinearMap.ker_eq_bot.mp
  exact LinearMap.ker_eq_bot'.mpr fun s hs => Classical.byContradiction fun e => no_zeros b h r d e i p hs

theorem finite_and_bound : Module.Finite ℂ (H0 M) ∧ Module.finrank ℂ (H0 M) ≤ 1 := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X.space)
  obtain ⟨i,hi⟩ := covers b x
  have j := evaluation_injective b h r d i ⟨x,hi⟩
  have f := Module.Finite.of_injective _ j
  exact ⟨f,(LinearMap.finrank_le_finrank_of_injective j).trans_eq (Module.finrank_self ℂ)⟩

theorem sections_dimension :
    Module.Finite ℂ (H0 M) ∧
      (Module.finrank ℂ (H0 M) = 0 ∨ Module.finrank ℂ (H0 M) = 1) ∧
      (Module.finrank ℂ (H0 M) = 1 ↔ cl b = 0) := by
  have ⟨f,hf⟩ := finite_and_bound b h r d
  refine ⟨f,by omega,?_⟩
  have e : Module.finrank ℂ (H0 M) = 1 ↔ Nontrivial (H0 M) := by
    rw [← Module.finrank_pos_iff (R:=ℂ)]
    omega
  rw [e]
  constructor
  · intro hn
    obtain ⟨s,hs⟩ := exists_ne (0 : H0 M)
    exact trivial_of_section b h r d hs
  intro he
  obtain ⟨s,hs⟩ := has_section b he
  exact ⟨s,0,hs⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.FlatLine
