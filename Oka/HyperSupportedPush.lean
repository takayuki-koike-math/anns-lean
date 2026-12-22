module

public import Oka.HyperSupportedCategory

/-! Holomorphic derived direct image for complexes with proper total support, and preservation of compact supports. -/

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
variable [T2Space X]

include a b m in
theorem supported_closed (K : DerivedCategory.Plus (SheafOfModules.{0} R))
    (t : a.supported (properFamily f) K) :
    b.coherentLocal ((direct σ).rightDerivedFunctorPlus.obj K) :=
  a.proper_local b m K t.2 (fun _ _ _ _ _ _ e => disjoint_nhds_nhds.mpr e) t.1

abbrev supportedPush : a.DProper f ⥤ b.DLocal :=
  restrictFunctor (a.supported (properFamily f)) b.coherentLocal
    (direct σ).rightDerivedFunctorPlus (a.supported_closed b m)

theorem supportedPush_tri : (a.supportedPush b m).IsTriangulated :=
  inferInstance

variable [T2Space Y]

include a b m in
theorem compact_closed (K : DerivedCategory.Plus (SheafOfModules.{0} R))
    (t : a.supported (compactFamily X) K) :
    b.supported (compactFamily Y) ((direct σ).rightDerivedFunctorPlus.obj K) := by
  have w := a.supported_closed b m K ⟨t.1,proper_of_compact t.2⟩
  have i := image_support (σ := σ) K (each_proper (proper_of_compact t.2))
  have h : IsCompact (totalSupport K) := t.2.2
  exact ⟨w.1,w.2,(h.image f.hom.continuous).of_isClosed_subset (total_closed _ w.2) i⟩

abbrev compactPush : a.DCompact ⥤ b.DCompact :=
  restrictFunctor (a.supported (compactFamily X)) (b.supported (compactFamily Y))
    (direct σ).rightDerivedFunctorPlus (a.compact_closed b m)

theorem compactPush_tri : (a.compactPush b m).IsTriangulated :=
  inferInstance

def compactPushIso :
    a.compactPush b m ⋙ (b.supported (compactFamily Y)).ι ≅
      (a.supported (compactFamily X)).ι ⋙ (direct σ).rightDerivedFunctorPlus :=
  restrictionIso _ _ _ (a.compact_closed b m)
end Oka.Grauert.Ringed.IsComplexSpace
