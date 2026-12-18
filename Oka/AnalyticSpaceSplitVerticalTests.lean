module

public import Oka.AnalyticSpaceSplitVertical

/-! A fixed-base split map is mono precisely for an epimorphism of modules, and epi precisely for a monomorphism. In the first case it is a closed immersion. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart SplitExtension


namespace Split
variable {X : AnalyticSpace}
variable {M N L : SheafOfModules.{0} X.R}
variable (m : Coherent X.R M) (n : Coherent X.R N) (l : Coherent X.R L)
variable (u : M ⟶ N) (v : N ⟶ L)

theorem vertical_epi : Epi (vertical m n u) ↔ Mono u := by
  constructor
  · intro e
    apply Abelian.mono_of_kernel_ι_eq_zero
    let c := kernel_coherent u m n
    apply vertical_injective c m
    apply (cancel_epi (vertical m n u)).mp
    rw [vertical_comp,vertical_comp,kernel.condition,zero_comp]
  intro e
  exact vertical_epi_of_mono m n u

theorem vertical_mono : Mono (vertical m n u) ↔ Epi u := by
  constructor
  · intro e
    apply Abelian.epi_of_cokernel_π_eq_zero
    let c := cokernel_coherent u m.1 n
    apply vertical_injective n c
    apply (cancel_mono (vertical m n u)).mp
    rw [vertical_comp,vertical_comp,cokernel.condition,comp_zero]
  intro e
  exact (vertical_closed_of_epi m n u).mono

theorem vertical_closed : ClosedImmersion (vertical m n u) ↔ Epi u :=
  ⟨fun e => (vertical_mono m n u).mp e.mono,fun _ => vertical_closed_of_epi m n u⟩

theorem vertical_iso : IsIso (vertical m n u) ↔ IsIso u := by
  constructor
  · intro e
    have := (vertical_epi m n u).mp inferInstance
    have := (vertical_mono m n u).mp inferInstance
    exact isIso_of_mono_of_epi _
  intro e
  refine ⟨⟨vertical n m (inv u),?_,?_⟩⟩
  · rw [vertical_comp,IsIso.inv_hom_id,vertical_identity]
  rw [vertical_comp,IsIso.hom_inv_id,vertical_identity]
end Split
end Oka.Grauert.AnalyticSpace
