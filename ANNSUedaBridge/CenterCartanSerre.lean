module

public import ANNSUedaBridge.CohomologyModule
public import Oka.SerreSupport

/-! # ANNS IV.6.13. Transport Cartan and Serre finiteness along an equivariant sheaf isomorphism. -/

@[expose] public section
open Set Function CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ANNS.ChapterII OrderedCech OrderedCech.Comparison
namespace ANNS.ChapterIV.GermCohomology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
attribute [local instance] has_ext

open Oka.Grauert Oka.Stein Oka.Grauert.Serre
namespace Coeff.Scalar
set_option maxHeartbeats 300000
set_option Elab.async false
variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [SecondCountableTopology Y]
    {E : Y → Type} [∀ p,CommRing (E p)] {P : Coeff E}
    {A : Functions Y} (a : Oka.Grauert.Atlas A) (M : SheafOfModules.{0} A.R)
    (hM : Oka.AnalyticSheaf.Coherent A.R M)

include a hM in
theorem finiteH (s : Scalar P) (e : P.sheaf ≅ under M)
    (he : ∀ z,s.act z ≫ e.hom = e.hom ≫ mult M (a.scalars z)) :
    let _ := s.module
    FiniteDimensional ℂ P.HOne := by
  let _ := s.module
  let _ := complexModule a.scalars M 1
  let _ : FiniteDimensional ℂ ((under M).H 1) := cartan_serre a hM 1
  let f : P.HOne →ₗ[ℂ] (under M).H 1 :=
    { toFun := Sheaf.H.map e.hom 1
      map_add' := map_add _
      map_smul' := by
        intro z x
        change Sheaf.H.map e.hom 1 (Sheaf.H.map (s.act z) 1 x) =
          Sheaf.H.map (mult M (a.scalars z)) 1 (Sheaf.H.map e.hom 1 x)
        rw [← Sheaf.H.map_comp_apply,he,Sheaf.H.map_comp_apply] }
  refine FiniteDimensional.of_injective f ?_
  have h : LeftInverse (Sheaf.H.map e.inv 1) f := by
    intro x
    change Sheaf.H.map e.inv 1 (Sheaf.H.map e.hom 1 x) = x
    rw [← Sheaf.H.map_comp_apply,e.hom_inv_id,Sheaf.H.map_id_apply]
  exact h.injective

end Coeff.Scalar

end
end ANNS.ChapterIV.GermCohomology
