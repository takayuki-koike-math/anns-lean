module

public import ANNSUedaBridge.RossiConsequences

/-! # ANNS IV.6.15, arbitrary dimension. The actual kernel test for arbitrary codimension -/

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
open Coherence ThickModel QuotientCoherence
open RossiTest
namespace FormalPrinciple
attribute [local instance] OrderedCech.has_ext
open Oka Oka.Grauert Oka.Stein Oka.AnalyticSheaf Oka.Grauert.Serre
open Oka.Grauert.IdealFamily Oka.Grauert.StalkModule Oka.Grauert.JetInterpolation
open scoped Classical
variable {R : LocRingSpC}
    {A : Set R.space} {U : Opens R.space} {n : ℕ}

/-- Transport general ideal powers from the local rings of the ringed space
to those of the module structure sheaf. No local principality is assumed. -/
theorem power_mem (h : IsComplexSpace R) (p : R.space) (hp : p ∈ U)
    (a : Ringed.Sections R.space U)
    (ha : germAt R hp a ∈ ((vanishing R A).atPoint p)^n) :
    let _ := StalkRing.ring (thickening h) p
    StalkRing.germ (structureSheaf R) hp a ∈ (Rossi.family R A p)^n := by
  let _ := StalkRing.ring (thickening h) p
  have b : Ideal.map (forgetStalk R p) ((vanishing R A).atPoint p) ≤ Rossi.family R A p := by
    refine Ideal.map_le_iff_le_comap.mpr fun x hx => ?_
    rw [Ideal.mem_comap,Rossi.family,Ideal.mem_comap,RingEquiv.symm_apply_apply]
    exact hx
  have k := Ideal.mem_map_of_mem (forgetStalk R p) ha
  rw [Ideal.map_pow] at k
  rw [← forgetStalk_germ]
  exact (pow_le_pow_left' b n) k

theorem killed_smul {M : SheafOfModules.{0} (structureSheaf R)}
    (h : IsComplexSpace R) (a : Ringed.Sections R.space U)
    (ha : ∀ (p : R.space) (hp : p ∈ U), germAt R hp a ∈ ((vanishing R A).atPoint p)^n)
    (s : Transfer.Sec M U) :
    Transfer.action (Rossi.toQuotient h A M n) U
      ((a : Transfer.Coeff (structureSheaf R) U) • s) = 0 := by
  refine project_zero (S := structureSheaf R) (M := M) (V := U) R.scalar (IdealFamily.part R.scalar
    (IdealFamily.power (thickening h) (Rossi.family R A) n) M) ((a : Transfer.Coeff (structureSheaf R) U) • s) ?_
  intro y hy
  let _ := StalkRing.ring (thickening h) y
  let _ := structureAt R.scalar M y
  rw [← act_germ]
  change (StalkRing.germ (structureSheaf R) hy a) • ComplexStalk.germ R.scalar M hy s ∈
    (Rossi.family R A y)^n • (⊤ : Submodule (StalkRing.stalk (structureSheaf R) y)
      (ComplexStalk.G R.scalar M y))
  exact Submodule.smul_mem_smul (power_mem h y hy a (ha y hy))
    (Submodule.mem_top : ComplexStalk.germ R.scalar M hy s ∈ (⊤ : Submodule _ _))

theorem killed (h : IsComplexSpace R) (a : Ringed.Sections R.space U)
    (ha : ∀ (p : R.space) (hp : p ∈ U), germAt R hp a ∈ ((vanishing R A).atPoint p)^n) :
    Transfer.action (Rossi.toQuotient h A (scalars R) n) U a = 0 := by
  have k := killed_smul (M:=scalars R) h a ha (1 : Ringed.Sections R.space U)
  change Transfer.action (Rossi.toQuotient h A (scalars R) n) U (a * 1 : Ringed.Sections R.space U) = 0 at k
  rwa [mul_one] at k

end FormalPrinciple
end
end ANNS.ChapterIV.JetTopology
