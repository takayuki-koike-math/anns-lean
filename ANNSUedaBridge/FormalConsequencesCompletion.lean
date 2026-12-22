module

public import ANNSUedaBridge.FormalIVCoherentStalks
public import ANNSUedaBridge.FormalTensorProposition

/-! # ANNS IV.2.19. Completion on coherent modules, pp. 614–615 -/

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
namespace FormalSpace

open Completed

open ANNS.ChapterIV.SteinLimit

/-- IV.2.19. The structure sheaf needed in the local presentation argument is
coherent by IV.2.18 followed by IV.2.15. -/
theorem coherent_completion (h : IsComplexSpace R) (hj : J.IsCoherent)
    {M : Sh R} (hm : Coherent M) : Coherent (sheaf J M) :=
  Completed.coherent h hj hm (proposition_2_15 (formal h hj)).1

/-- Exactness on short exact sequences, the canonical tensor comparison,
the finite quotients, flatness at every point and coherence. -/
theorem proposition_2_19 (h : IsComplexSpace R) (hj : J.IsCoherent)
    {M : Sh R} (hm : Coherent M) : CompletionFormulas J M ∧ Coherent (sheaf J M) :=
  ⟨proposition_2_19_core h hj hm, coherent_completion h hj hm⟩

/-- Completion with both the domain and the codomain restricted to coherent sheaves. -/
def coherentCompletion (h : IsComplexSpace R) (hj : J.IsCoherent) :
    (coherentModules R).FullSubcategory ⥤ (coherentModules (object J)).FullSubcategory :=
  (coherentModules (object J)).lift ((coherentModules R).ι ⋙ completion J)
    (fun M => coherent_completion h hj (M:=M.obj) M.property)

/-- The tensor formula is natural with respect to all maps of coherent sheaves. -/
def coherentTensorIso (h : IsComplexSpace R) (hj : J.IsCoherent) :
    (coherentModules R).ι ⋙ pull J ≅
      coherentCompletion h hj ⋙ (coherentModules (object J)).ι :=
  tensorNatIso h hj

end FormalSpace
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
