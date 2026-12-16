module

public import ANNS.ChapterII.InternalHomProjective
public import ANNS.ChapterII.InternalHomFinite
public import ANNS.ChapterII.InternalHomTensorIso

/-! # ANNS II.3.103, II.3.108. Lifting through the actual short exact sequence of internal Hom sheaves. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.InternalHom

open Modules
open SheafModules FunctionRegularity
variable {S : TopCat.{0}} (B : Functions S)

variable [T2Space S] [ParacompactSpace S] (hp : B.toFunctionRegularity.Partitions)
    {C : ShortComplex (Modules.Mod (space B))}
    {M : Modules.Mod (space B)}

include hp in
theorem obstruction_zero (M N : Modules.Mod (space B)) :
    IsZero ((sheafCohomology S B.toFunctionRegularity.sheaf ⊤ 1).obj (homSheaf M N)) :=
  (proposition_3_63_iii _ _ (fine_of_partitions _ hp (homSheaf M N))).2 1 (by decide)

include hp in
theorem lift_on_sequence (h : FiniteLocallyFree M) (hs : C.ShortExact) (a : M ⟶ C.X₃) :
    ∃ b : M ⟶ C.X₂, b ≫ C.g = a := by
  have he := post_exact (framed h) hs
  obtain ⟨s,hs'⟩ := Splitting.epi_of_H1_zero he (obstruction_zero B hp M C.X₁)
    (globals M C.X₃ a)
  refine ⟨(globals M C.X₂).symm s,(globals M C.X₃).injective ?_⟩
  rw [globals_post,Equiv.apply_symm_apply]
  exact hs'

include hp in
theorem proposition_3_108_sequence (h : FiniteLocallyFree C.X₃) (hs : C.ShortExact) :
    ∃ s : C.X₃ ⟶ C.X₂, s ≫ C.g = 𝟙 C.X₃ :=
  lift_on_sequence B hp h hs (𝟙 C.X₃)

end ANNS.ChapterII.Ringed.InternalHom
