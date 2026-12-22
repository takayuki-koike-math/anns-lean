module

public import ANNSUedaBridge.GlobalInfiniteOrder
public import ANNS.ChapterIII.GrauertRossi
public import ANNS.ChapterIII.RossiQuotient

/-! # ANNS IV.6.15. The jet projection on sections and injectivity on additive cohomology -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

open CategoryTheory CategoryTheory.Limits Opposite
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence ThickModel
namespace RossiTest
attribute [local instance] OrderedCech.has_ext
open Oka Oka.Grauert Oka.Stein Oka.AnalyticSheaf Oka.Grauert.Serre
open Oka.Grauert.IdealFamily Oka.Grauert.StalkModule Oka.Grauert.JetInterpolation
open scoped Classical
variable {R : LocRingSpC} {M : SheafOfModules.{0} (structureSheaf R)}
    {A : Set R.space} {U : Opens R.space} {n : ℕ}


private theorem action_vanish {Y : Type} [TopologicalSpace Y]
    {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)} {L M N : SheafOfModules.{0} S}
    {V : Opens Y} (f : L ⟶ M) (g : M ⟶ N) (h : f ≫ g = 0) (t : Transfer.Sec L V) :
    Transfer.action g V (Transfer.action f V t) = 0 := by
  exact congrArg (fun q : L ⟶ N => Transfer.action q V t) h

/-- A section in the prescribed ideal multiple at every point maps to zero.
No finite generation assumption on the ideal family is needed here. -/
theorem project_zero {Y : Type} [TopologicalSpace Y] {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
    (c : ℂ →+* Transfer.Coeff S ⊤) {M : SheafOfModules.{0} S} {V : Opens Y}
    (P : ∀ y : Y, JetInterpolation.Part c M y) (s : Transfer.Sec M V)
    (hs : ∀ (y : Y) (hy : y ∈ V), ComplexStalk.germ c M hy s ∈ P y) :
    Transfer.action (JetInterpolation.reduce c P) V s = 0 := by
  exact action_vanish (JetInterpolation.inclusion c P) (JetInterpolation.reduce c P)
    (cokernel.condition _) (sectionOf c P s hs)

/-- A local equation that vanishes on A contributes its actual germ to Rossi's ideal. -/
theorem equation (a : Ringed.Sections R.space U)
    (ha : ∀ y : U, y.val ∈ A → R.value y a = 0) (p : R.space) (hp : p ∈ U) :
    StalkRing.germ (structureSheaf R) hp a ∈ Rossi.family R A p := by
  rw [Rossi.family, Ideal.mem_comap, ← forgetStalk_germ, RingEquiv.symm_apply_apply]
  exact (vanishing_germ hp a).mpr (Eventually.of_forall fun y hy => ha ⟨y,hy⟩)

/-- The quotient kills the μth power of this equation times any section. -/
theorem power_zero (h : IsComplexSpace R) (a : Ringed.Sections R.space U)
    (ha : ∀ y : U, y.val ∈ A → R.value y a = 0) (s : Transfer.Sec M U) (μ : ℕ) :
    Transfer.action (Rossi.toQuotient h A M μ) U
      ((a ^ μ : Transfer.Coeff (structureSheaf R) U) • s) = 0 := by
  refine project_zero (S := structureSheaf R) (M := M) (V := U) R.scalar (IdealFamily.part R.scalar
    (IdealFamily.power (thickening h) (Rossi.family R A) μ) M) ((a ^ μ : Transfer.Coeff (structureSheaf R) U) • s) ?_
  intro y hy
  let _ := StalkRing.ring (thickening h) y
  let _ := structureAt R.scalar M y
  rw [← act_germ]
  change (StalkRing.germ (structureSheaf R) hy (a ^ μ)) • ComplexStalk.germ R.scalar M hy s ∈
    (Rossi.family R A y)^μ • (⊤ : Submodule (StalkRing.stalk (structureSheaf R) y)
      (ComplexStalk.G R.scalar M y))
  rw [map_pow]
  exact Submodule.smul_mem_smul (Ideal.pow_mem_pow (equation a ha y hy) μ) (Submodule.mem_top : ComplexStalk.germ R.scalar M hy s ∈ (⊤ : Submodule _ _))

/-- Transport the actual III.2.188 arrow across II.3.61. -/
theorem additive (h : IsComplexSpace R) (q : ℕ)
    (t : Injective (Rossi.restriction h A M n q)) :
    Injective (Sheaf.H.map (Canonical.mapAb (Rossi.toQuotient h A M n)) q) := by
  intro x y e
  obtain ⟨x,rfl⟩ := (Underlying.compare M q).surjective x
  obtain ⟨y,rfl⟩ := (Underlying.compare M q).surjective y
  apply congrArg
  apply t
  apply (Underlying.compare (Rossi.thickQuotient h A M n) q).injective
  exact (Underlying.compare_natural _ q x).trans
    (e.trans (Underlying.compare_natural _ q y).symm)

end RossiTest
end
end ANNS.ChapterIV.JetTopology
