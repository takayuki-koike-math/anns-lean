module

public import Oka.SaturationDiscrete

/-! Sections of the saturation interpolate arbitrary jets of the local span on every closed discrete subset. -/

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

theorem map_power (u : M ⟶ N) (p : Y) (n : ℕ) {v : ComplexStalk.G c M p}
    (h : v ∈ power D c M p n) :
    ComplexStalk.morph c p u v ∈ power D c N p n := by
  let _ := StalkRing.ring D p
  let _ := structureAt c M p
  let _ := structureAt c N p
  let f := FormalComparison.linear c p u
  refine Submodule.smul_induction_on (p := fun v => f v ∈ power D c N p n) h ?_ ?_
  · intro a ha w _
    rw [map_smul]
    exact Submodule.smul_mem_smul ha Submodule.mem_top
  · intro v w hv hw
    rw [map_add]
    exact Submodule.add_mem _ hv hw

variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (b : Atlas B) (H : IsStein B) (hM : Coherent S M)
variable (hs : Coherent S (SheafOfModules.unit S))
include b H hM

theorem interpolate (d : Remmert.Isolated E) (n : E → ℕ)
    (v : ∀ y : E, ComplexStalk.G c M y.val) (h : ∀ y : E, v y ∈ localSpan c P y.val) :
    ∃ s ∈ saturate P, ∀ y : E, atPoint c M y.val s - v y ∈ power D c M y.val (n y) := by
  let K := associated P
  have t (y : E) : ∃ w, ComplexStalk.morph c y.val K.ι w = v y := by
    have e := h y
    rw [← stalk_eq D c P b hM] at e
    exact e
  choose w hw using t
  obtain ⟨s,hs⟩ := jets D c b (coherent D c P b hM) H d n w
  refine ⟨action K.ι ⊤ s,(show K.obj (op ⊤) from s).property,fun y => ?_⟩
  have e := map_power D c K.ι _ _ (hs y)
  rwa [map_sub,hw,at_map] at e

theorem prescribe (d : Remmert.Isolated E) (n : E → ℕ) (t : E → Sec M ⊤)
    (h : ∀ y, t y ∈ P) :
    ∃ s ∈ saturate P, ∀ y : E, atPoint c M y.val s - atPoint c M y.val (t y) ∈
      power D c M y.val (n y) :=
  interpolate D c P b H hM d n _ (fun y => element c _ (h y) y.val)
end Oka.Grauert.Saturation
