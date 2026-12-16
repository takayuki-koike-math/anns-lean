module

public import Oka.GenerationDerived
public import Oka.GenerationDetection

/-! Global sections over a Stein space detect monomorphisms, epimorphisms and isomorphisms of coherent modules, also on thickenings. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Generation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan FibrePairs Thickening
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {M N : SheafOfModules.{0} S}
variable (e : M ⟶ N)

theorem epi_of_onto (g : Epi (Evaluation N)) (h : Function.Surjective (action e ⊤)) :
    Epi e := by
  apply Preadditive.epi_of_cancel_zero
  intro L v hv
  apply detects g
  intro t
  obtain ⟨s,rfl⟩ := h t
  rw [action_comp,hv]
  rfl

theorem mono_of_injective (g : Epi (Evaluation (kernel e))) (h : Function.Injective (action e ⊤)) :
    Mono e := by
  apply Abelian.mono_of_kernel_ι_eq_zero
  apply detects g
  intro s
  apply h
  rw [map_zero,action_comp,kernel.condition]
  rfl

variable [T2Space Y] [LocallyCompactSpace Y] [SigmaCompactSpace Y]
variable (D : Thickening S B) (H : IsStein B) (hm : Coherent S M) (hn : Coherent S N)

include D H hm hn

theorem epi_iff : Epi e ↔ Function.Surjective (action e ⊤) :=
  ⟨fun _ => lift_of_vanish (under_exact (kernel_exact (v := e)))
    (D.theoremB H (kernel_coherent e hm hn) Nat.one_pos),epi_of_onto e (D.theoremA H hn)⟩

theorem mono_iff : Mono e ↔ Function.Injective (action e ⊤) :=
  ⟨fun he => Cech.inj he ⊤,mono_of_injective e (D.theoremA H (kernel_coherent e hm hn))⟩

theorem iso_iff : IsIso e ↔ Function.Bijective (action e ⊤) := by
  rw [Function.Bijective,← epi_iff e D H hm hn,← mono_iff e D H hm hn]
  exact ⟨fun _ => ⟨inferInstance,inferInstance⟩,fun ⟨_,_⟩ => isIso_of_mono_of_epi e⟩
end Oka.Grauert.Generation
