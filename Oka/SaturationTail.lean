module

public import Oka.SaturationReduction
public import Oka.JetInterpolationNecessary

/-! Sections vanishing modulo the maximal ideal at all but finitely many points of a discrete set form a proper submodule when infinitely many of the stalks are nonzero. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Saturation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule JetInterpolation
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {M N : SheafOfModules.{0} S} {E F Z : Set Y} {p y : Y} {U V W : Opens Y}
variable (P Q : Submodule (Coeff S ⊤) (Sec M ⊤)) (K L : M.Submodule)

variable (M) (E : Set Y)

def tail : Submodule (Coeff S ⊤) (Sec M ⊤) where
  carrier := {s | ∀ᶠ y : E in cofinite, atPoint c M y.val s ∈ power D c M y.val 1}
  zero_mem' := by
    rw [mem_ofPred_eq]
    refine Eventually.of_forall fun y => ?_
    let _ := structureAt c M y.val
    rw [atPoint,ComplexStalk.at_zero]
    exact Submodule.zero_mem _
  add_mem' := by
    intro s t h k
    simp only [mem_ofPred_eq] at h k ⊢
    filter_upwards [h,k] with y hy ky
    let _ := structureAt c M y.val
    rw [atPoint,ComplexStalk.at_add]
    exact Submodule.add_mem _ hy ky
  smul_mem' := by
    intro r s h
    simp only [mem_ofPred_eq] at h ⊢
    filter_upwards [h] with y hy
    let _ := structureAt c M y.val
    rw [scalar]
    exact Submodule.smul_mem _ _ hy

variable {M E} (b : Atlas B) (hM : Coherent S M)

include b hM

theorem nonzero_jet (hp : p ∈ moduleSupport M) :
    ∃ v : ComplexStalk.G c M p, v ∉ power D c M p 1 := by
  by_contra! e
  exact ((Adic.stalk_zero_iff c p hM.1).mp
    (StalkModule.nakayama c M p D b hM.1 _ le_rfl 0 e)) hp

variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (H : IsStein B) (d : Remmert.Isolated E)
include H d

theorem tail_proper [Infinite E] (i : E ⊆ moduleSupport M) : tail D c M E ≠ ⊤ := by
  choose v hv using fun y : E => nonzero_jet D c b hM (i y.property)
  obtain ⟨s,hs⟩ := jets D c b hM H d (fun _ => 1) v
  intro he
  have h : s ∈ tail D c M E := he.ge Submodule.mem_top
  obtain ⟨y,hy⟩ := (show ∀ᶠ y : E in cofinite, atPoint c M y.val s ∈ power D c M y.val 1 from h).exists
  exact hv y (by simpa only [sub_sub_cancel] using (power D c M y.val 1).sub_mem hy (hs y))
end Oka.Grauert.Saturation
