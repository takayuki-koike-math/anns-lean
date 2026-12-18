module

public import Oka.SharpPower

/-! A multiplier annihilates a section that is zero near the prescribed discrete set. It is congruent to 1 to all the requested finite orders there. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Nullstellensatz
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing Stein.Thickening StalkModule JetInterpolation
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y} {p : Y} {J : Type} [Fintype J]
variable (D : Thickening S B) (b : Atlas B)
variable (c : ℂ →+* Coeff S ⊤)
variable {E : Set Y} {M N : SheafOfModules.{0} S} (d : Remmert.Isolated E) (n : E → ℕ)

def times (s : Sec M ⊤) : SheafOfModules.unit S ⟶ M :=
  M.unitHomEquiv.symm (asSection s)

theorem times_global (s : Sec M ⊤) (a : Coeff S ⊤) :
    action (times s) ⊤ a = a • s := by
  change a • rst M (le_rfl (a := (⊤ : Opens Y))) s = _
  rw [rst_id]

variable [T2Space Y] [LocallyCompactSpace Y] [SigmaCompactSpace Y]
variable (H : IsStein B) (hs : Coherent S (SheafOfModules.unit S))
include b c d H hs

theorem multiplier (hm : Coherent S M) (s : Sec M ⊤)
    (h : ∀ y : E, atPoint c M y.val s = 0) :
    ∃ r : Coeff S ⊤, r • s = 0 ∧ ∀ y : E,
      global S y.val r - 1 ∈ maximal D y.val ^ n y := by
  let v := fun y : E => atPoint c (SheafOfModules.unit S) y.val (1 : Coeff S ⊤)
  have he (y : E) : ComplexStalk.morph c y.val (times s) (v y) = 0 := by
    unfold v
    rw [at_map,times_global,one_smul,h]
  obtain ⟨r,hr,e⟩ := homogeneous D c d b hs hm (times s) H n v he
  refine ⟨r,(times_global s r).symm.trans hr,fun y => ?_⟩
  let _ := structureAt c (SheafOfModules.unit S) y.val
  apply (unitEquiv_power D c _ _).mp
  rw [map_sub,unitEquiv_global,← map_one (global S y.val),unitEquiv_global]
  exact e y

theorem multiplier_lift (hm : Coherent S M) (hn : Coherent S N) (w : M ⟶ N)
    (s : Sec N ⊤) (h : ∀ y : E, ∃ (V : Opens Y), y.val ∈ V ∧
      ∃ t : Sec M V, action w V t = rst N le_top s) :
    ∃ r : Coeff S ⊤, (∃ t, action w ⊤ t = r • s) ∧ ∀ y : E,
      global S y.val r - 1 ∈ maximal D y.val ^ n y := by
  have he (y : E) : atPoint c _ y.val (action (cokernel.π w) ⊤ s) = 0 := by
    obtain ⟨V,hv,t,ht⟩ := h y
    rw [atPoint,← ComplexStalk.at_res c le_top hv,← action_res,← ht,action_comp,
      cokernel.condition]
    exact ComplexStalk.at_zero c hv
  obtain ⟨r,hr,e⟩ := multiplier D b c d n H hs (cokernel_coherent w hm.1 hn) _ he
  refine ⟨r,(Generation.coker w D H hm hn _).mpr ?_,e⟩
  rw [map_smul]
  exact hr
end Oka.Grauert.Nullstellensatz
