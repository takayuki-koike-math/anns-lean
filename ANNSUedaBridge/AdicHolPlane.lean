module

public import ANNSUedaBridge.AdicTaylorMap

/-! # ANNS IV.2.20–24. The rings of holomorphic functions on variable open subsets of the plane -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

open CategoryTheory Opposite
open scoped Classical
namespace CommonDomain
open ANNS.HolomorphicGerm
variable {U V W : Opens ℂ} {c : ℂ}

def extZero (a : U → ℂ) (z : ℂ) : ℂ := if h : z ∈ U then a ⟨z,h⟩ else 0

theorem ext_eq (a : U → ℂ) {z : ℂ} (hz : z ∈ U) :
    extZero a z = a ⟨z,hz⟩ := dite_eq_left hz

theorem analytic (a : U → ℂ) {f : ℂ → ℂ} (e : EqOn (extZero a) f U)
    (h : AnalyticOnNhd ℂ f U) : AnalyticOnNhd ℂ (extZero a) U := by
  intro z hz
  exact (h z hz).congr (e.eventuallyEq_of_mem (U.isOpen.mem_nhds hz)).symm

def hol (U : Opens ℂ) : Subring (U → ℂ) where
  carrier := {a | AnalyticOnNhd ℂ (extZero a) U}
  zero_mem' := analytic _ (f:=fun _ => 0) (fun _ h => ext_eq _ h) (fun _ _ => analyticAt_const)
  one_mem' := analytic _ (f:=fun _ => 1) (fun _ h => ext_eq _ h) (fun _ _ => analyticAt_const)
  add_mem' := by
    intro a b ha hb
    apply analytic _ (f:=extZero a + extZero b) _ (fun z h => (ha z h).add (hb z h))
    intro z hz
    rw [ext_eq _ hz,Pi.add_apply,Pi.add_apply,ext_eq _ hz,ext_eq _ hz]
  mul_mem' := by
    intro a b ha hb
    apply analytic _ (f:=extZero a * extZero b) _ (fun z h => (ha z h).mul (hb z h))
    intro z hz
    rw [ext_eq _ hz,Pi.mul_apply,Pi.mul_apply,ext_eq _ hz,ext_eq _ hz]
  neg_mem' := by
    intro a ha
    apply analytic _ (f:=-extZero a) _ (fun z h => (ha z h).neg)
    intro z hz
    rw [ext_eq _ hz,Pi.neg_apply,Pi.neg_apply,ext_eq _ hz]

abbrev Hol (U : Opens ℂ) := ↥(hol U)

theorem represented (a : Hol U) : AnalyticOnNhd ℂ (extZero a.val) U := a.property

def sectionOf {f : ℂ → ℂ} (h : AnalyticOnNhd ℂ f U) : Hol U :=
  ⟨fun p => f p,analytic _ (fun _ hz => ext_eq _ hz) h⟩

def restrict (i : V ≤ U) : Hol U →+* Hol V where
  toFun a := ⟨fun p => a.val ⟨p,i p.property⟩,by
    refine analytic _ (f:=extZero a.val) ?_ ((represented a).mono i)
    intro z hz
    rw [ext_eq _ hz,ext_eq _ (i hz)]⟩
  map_zero' := rfl
  map_one' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

end CommonDomain
end
end ANNS.ChapterIV.JetTopology
