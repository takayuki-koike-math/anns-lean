module

public import ANNSUedaBridge.FormalModuleFunctor
public import ANNSUedaBridge.FormalModuleLeftExact
public import ANNS.ChapterII.SheafModuleCriteria
public import Oka.LocalImage

/-! # ANNS IV.2.19. Left exactness, stated inside the abelian category of sheaves of modules -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open scoped Classical
namespace FormalPrinciple.Change

variable {R : LocRingSpC} {J D : DefiningIdeal R} {C : Set R.space} {U V : Opens C}
    {x : R.space} {m n : ℕ} {A B : Opens R.space} {p : J.base}

open ModuleTower
namespace FormalSpace.Completed
open JetStage

variable {M N P : Sh R} {L : Type}

variable {S : ShortComplex (Sh R)}

theorem mono (h : IsComplexSpace R) (J : DefiningIdeal R)
    (f : M ⟶ N) [Mono f] (hn : Coherent N) : Mono (morphism J f) :=
  (SheafModules.mono_iff_sections_injective (X := J.base)
    (ComplexGeometry.structureSheaf (object J)) _).mpr
      fun U => vectors_injective (C := J.support) h J f hn U

theorem exact (h : IsComplexSpace R) (hj : J.IsCoherent) (e : S.ShortExact)
    (hm : Coherent S.X₁) (hn : Coherent S.X₂) : (S.map (completion J)).Exact := by
  apply (Oka.Transfer.exact_iff _).mpr
  intro U t ht x b
  obtain ⟨s,w⟩ := (vectors_exact (C := J.support) h hj e hm hn U t).mp ht
  exact ⟨U,le_rfl,b,s,w.trans (Oka.Transfer.rst_id _ _).symm⟩

end FormalSpace.Completed
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
