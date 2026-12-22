module

public import ANNSUedaBridge.FormalClosedRead

/-! # ANNS IV.2.17. The quotient module is the direct image of the closed structure sheaf -/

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

namespace ClosedFormal
open JetStage

open FormalSpace.Completed ModuleTower Cartier.Pullback
variable {S T : LocRingSpC} {M N : Sh R}

open CategoryTheory.Limits

abbrev closedModule (J : DefiningIdeal R) := direct J.inclusionMap

abbrev project (J : DefiningIdeal R) := restrictScalars J.inclusionMap

instance project_epi (J : DefiningIdeal R) : Epi (project J) := restrict_epi J.presentation

theorem kills (J : DefiningIdeal R) : J.sub.ι ≫ project J = 0 := by
  apply SheafOfModules.hom_ext
  ext U s
  exact (J.kernel_iff _).mpr s.property

theorem closed_exact (J : DefiningIdeal R) :
    (ShortComplex.mk J.sub.ι (project J) (kills J)).Exact := by
  apply (Oka.Transfer.exact_iff _).mpr
  intro U t e x b
  exact ⟨U,le_rfl,b,⟨t,(J.kernel_iff t).mp e⟩,(Oka.Transfer.rst_id (scalars R) t).symm⟩

/-- The module analogue of the direct image assertion in (156). -/
def closedIso (J : DefiningIdeal R) : cokernel J.sub.ι ≅ closedModule J := by
  let S := ShortComplex.mk J.sub.ι (project J) (kills J)
  have a : S.Exact := closed_exact J
  letI : Epi S.g := project_epi J
  let q := cokernel.π J.sub.ι
  have l : S.f ≫ q = 0 := cokernel.condition _
  let u := cokernel.desc J.sub.ι (project J) (kills J)
  have i : q ≫ u = project J := cokernel.π_desc _ _ _
  have j : project J ≫ a.desc q l = q := a.g_desc q l
  refine ⟨u,a.desc q l,?_,?_⟩
  · apply (cancel_epi q).mp
    rw [← Category.assoc,i,j,Category.comp_id]
  · apply (cancel_epi (project J)).mp
    rw [← Category.assoc,j,i,Category.comp_id]

theorem closedIso_hom (J : DefiningIdeal R) :
    cokernel.π J.sub.ι ≫ (closedIso J).hom = project J := cokernel.π_desc _ _ _

theorem closed_coherent (hs : CoherentRing (ComplexGeometry.structureSheaf R))
    (hj : LocallyFinitelyGenerated J.asModule) : Coherent (closedModule J) :=
  Coherent.of_iso ((coherent_iff_oka _).mpr (Oka.Grauert.cokernel_coherent J.sub.ι
    (isFiniteType_of_local hj) ((coherent_iff_oka _).mp hs))) (closedIso J)

end ClosedFormal
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
