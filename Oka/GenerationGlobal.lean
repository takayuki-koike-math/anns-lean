module

public import Oka.GenerationLocal

/-! Global extension reduces to neighbourhoods of the exceptional components, one fibre at a time. The obstruction is a section of a coherent cokernel. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Generation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan FibrePairs Thickening
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable {x y : X} {Z K L : Set X} {E : Set Y} {V W : Opens Y} {U P Q : Opens X}
variable {I : Type} [Fintype I]
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (b : Atlas B) (H : IsStein B)
variable (hf : ProperSupport f M) (hM : Coherent R M)
variable (hN : Coherent R N) (e : M ⟶ N) [Epi e]
variable (s : Sec N ⊤)

abbrev obstructionSheaf := cokernel ((direct u.σ).map e)

def obstruction : Sec (obstructionSheaf u e) ⊤ :=
  action (cokernel.π ((direct u.σ).map e)) ⊤ ((upstairs u.σ N ⊤).symm s)

include a b hf hM hN

omit hN [Epi e] in
theorem direct_coherent : Coherent S (push u.σ M) :=
  coherent_via_iso (zeroth u.σ M).symm (grauert_on_support u a b hf hM 0)

theorem coherent : Coherent S (obstructionSheaf u e) :=
  cokernel_coherent _ (direct_coherent u a b hf hM).1
    (direct_coherent u a b (hf.mono (Parameter.epi_support M e)) hN)

include H u

theorem obstruction_zero :
    (∃ t : Sec M ⊤, action e ⊤ t = s) ↔ obstruction u e s = 0 :=
  coker ((direct u.σ).map e) D H (direct_coherent u a b hf hM)
    (direct_coherent u a b (hf.mono (Parameter.epi_support M e)) hN) _

theorem obstructs :
    Function.Surjective (fun t => obstruction u e t) :=
  (epi_iff (cokernel.π ((direct u.σ).map e)) D H
    (direct_coherent u a b (hf.mono (Parameter.epi_support M e)) hN)
    (coherent u a b hf hM hN e)).mp inferInstance

theorem global_iff :
    (∃ t : Sec M ⊤, action e ⊤ t = s) ↔
      ∀ p, Near e s (exceptional f (moduleSupport M) ∩ Fiber f p) :=
  (obstruction_zero u a b H hf hM hN e s).trans
    ((local_coker ((direct u.σ).map e) _).symm.trans (local_iff u.σ hf e s))
end Oka.Grauert.Generation
