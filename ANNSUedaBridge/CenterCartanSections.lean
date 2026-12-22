module

public import ANNSUedaBridge.CenterCartanSerre

/-! # ANNS IV.6.13. Cartan and Serre finiteness on sections with the correct scalar action. -/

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
theorem finiteSections {N : Type*} [AddCommGroup N] [Module ℂ N]
    (f : N →+ ((under M).obj.obj (op ⊤) : AddCommGrpCat))
    (hi : Injective f)
    (hl : ∀ z : ℂ,∀ x : N,f (z • x) = (mult M (a.scalars z)).hom.app (op ⊤) (f x)) :
    FiniteDimensional ℂ N := by
  let _ := complexModule a.scalars M 0
  let _ : FiniteDimensional ℂ ((under M).H 0) := cartan_serre a hM 0
  let t := isTerminalTop (α := Opens (TopCat.of Y))
  let e := (Sheaf.H.equiv₀.{0} (under M) t).symm
  let g : N →ₗ[ℂ] (under M).H 0 :=
    { toFun := fun x => e (f x)
      map_add' := fun x y => by rw [map_add,map_add]
      map_smul' := by
        intro z x
        change e (f (z • x)) = Sheaf.H.map (mult M (a.scalars z)) 0 (e (f x))
        rw [hl]
        exact (Sheaf.H.equiv₀_symm_naturality t _ _).symm }
  exact FiniteDimensional.of_injective g (e.injective.comp hi)

end Coeff.Scalar

end
end ANNS.ChapterIV.GermCohomology
