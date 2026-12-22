module

public import ANNSUedaBridge.FormalModuleExact

/-! # ANNS IV.2.19. Recognizing a quotient via an explicit stalkwise kernel condition -/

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

open CategoryTheory.Limits
namespace Constraint

variable (D : ∀ x : R.space, Submodule (LocalRing R x) (At M x))
    (f : M ⟶ N) (h : ∀ (x : R.space) (z : At M x), atMap f x z = 0 ↔ z ∈ D x)

include h

theorem annihilates : inc D ≫ f = 0 := by
  apply SheafOfModules.hom_ext
  ext U s
  apply sec_ext (M:=N) (B:=U.unop)
  intro x b
  change atGerm N b (f.val.app U ((inc D).val.app U s)) = atGerm N b 0
  rw [map_zero,← atGerm_map]
  exact (h x _).mpr (mem D s b)

theorem sequence_exact :
    (ShortComplex.mk (inc D) f (annihilates D f h)).Exact := by
  apply (Oka.Transfer.exact_iff _).mpr
  intro U t e x b
  have k (y) (v : y ∈ U) : atGerm M v t ∈ D y := by
    apply (h y _).mp
    rw [atGerm_map]
    exact (congrArg (atGerm N v) (show f.val.app (op U) t = 0 from e)).trans (map_zero _)
  exact ⟨U,le_rfl,b,sectionOf D t k,(Oka.Transfer.rst_id M t).symm⟩

def quotientIso [Epi f] : cokernel (inc D) ≅ N := by
  let S := ShortComplex.mk (inc D) f (annihilates D f h)
  have a : S.Exact := sequence_exact D f h
  letI : Epi S.g := ‹Epi f›
  let q := cokernel.π (inc D)
  have l : S.f ≫ q = 0 := cokernel.condition _
  let u := cokernel.desc (inc D) f (annihilates D f h)
  have i : q ≫ u = f := cokernel.π_desc _ _ _
  have j : f ≫ a.desc q l = q := a.g_desc q l
  refine ⟨u,a.desc q l,?_,?_⟩
  · apply (cancel_epi q).mp
    rw [← Category.assoc,i,j,Category.comp_id]
  · apply (cancel_epi f).mp
    rw [← Category.assoc,j,i,Category.comp_id]

theorem quotientIso_hom [Epi f] :
    cokernel.π (inc D) ≫ (quotientIso D f h).hom = f :=
  cokernel.π_desc _ _ _

end Constraint


end FormalSpace.Completed
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
