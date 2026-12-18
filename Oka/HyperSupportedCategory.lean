module

public import Oka.HyperProperLocal

/-! Triangulated categories of locally bounded coherent cohomology with proper or compact total support. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed
open scoped Classical
namespace Oka.Grauert.Ringed.IsComplexSpace
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 158000
universe w w'
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {d : ℂ →+* Coeff R ⊤} {c : ℂ →+* Coeff S ⊤}
variable {f : TopCat.of X ⟶ TopCat.of Y} {σ : Arrow R S f}
variable (a : IsComplexSpace R d) (b : IsComplexSpace S c) (m : ComplexMap σ d c)
variable [HasDerivedCategory.{w} (SheafOfModules.{0} R)]
variable [HasDerivedCategory.{w'} (SheafOfModules.{0} S)]

def supported (B : SupportFamily X) :
    ObjectProperty (DerivedCategory.Plus (SheafOfModules.{0} R)) :=
  a.stable_coherent.plus ⊓ B.onLocal R

instance supported_iso (B : SupportFamily X) : (a.supported B).IsClosedUnderIsomorphisms := by
  unfold supported
  infer_instance

instance supported_tri (B : SupportFamily X) : (a.supported B).IsTriangulated := by
  unfold supported
  infer_instance

abbrev DProper (f : TopCat.of X ⟶ TopCat.of Y) := (a.supported (properFamily f)).FullSubcategory

abbrev DCompact := (a.supported (compactFamily X)).FullSubcategory

variable (K : DerivedCategory.Plus (SheafOfModules.{0} R))

omit [HasDerivedCategory.{w'} (SheafOfModules.{0} S)] in
theorem compact_supported_iff :
    a.supported (compactFamily X) K ↔
      a.stable_coherent.bounded K ∧ ∀ i, IsCompact (moduleSupport (coh K i)) := by
  change a.stable_coherent.plus K ∧ (compactFamily X).onLocal R K ↔ _
  rw [Hyper.compact_iff,a.stable_coherent.bounded_iff,a.stable_coherent.plus_iff]
  exact and_assoc.symm

omit [HasDerivedCategory.{w'} (SheafOfModules.{0} S)] in
theorem proper_supported_iff (p : IsProperMap f) :
    a.supported (properFamily f) K ↔ a.coherentLocal K :=
  ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,proper_of_local p h.2⟩⟩
end Oka.Grauert.Ringed.IsComplexSpace
