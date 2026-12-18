module

public import Oka.HyperLocalAmplitude

/-! Local boundedness above defines a triangulated subcategory even when there is no uniform global upper bound. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Pretriangulated Triangulated
open scoped Classical
namespace Oka.Grauert.Hyper
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 128000
open scoped Topology
universe w
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable [HasDerivedCategory.{w} (SheafOfModules.{0} R)]
variable (K : DerivedCategory.Plus (SheafOfModules.{0} R))
variable {L : DerivedCategory.Plus (SheafOfModules.{0} R)}

omit [HasDerivedCategory.{w} (SheafOfModules.{0} R)] in
theorem off_iso {M N : SheafOfModules.{0} R} (e : M ≅ N) {U : Opens X} (h : ZeroOn N U) :
    ZeroOn M U := by
  apply zeroOn_iff.mpr
  intro x k
  change x ∉ moduleSupport M
  rw [Locality.support_iso e]
  exact zeroOn_iff.mp h k

instance local_iso : (locallyBounded R).IsClosedUnderIsomorphisms where
  of_iso := by
    intro A B e t x
    obtain ⟨U,r,u,b⟩ := t x
    exact ⟨U,r,u,fun n k => off_iso
      ((DerivedCategory.Plus.homologyFunctor _ n).mapIso e.symm) (b n k)⟩

instance local_shift : (locallyBounded R).IsStableUnderShift ℤ where
  isStableUnderShiftBy r := by
    constructor
    intro A h x
    obtain ⟨U,v,u,b⟩ := h x
    exact ⟨U,v,u-r,fun n k => off_iso (shiftCoh A r n) (b (r+n) (by omega))⟩

theorem local_middle (T : Triangle (DerivedCategory.Plus (SheafOfModules.{0} R)))
    (e : T ∈ distTriang _) (a : locallyBounded R T.obj₁) (b : locallyBounded R T.obj₃) :
    locallyBounded R T.obj₂ := by
  intro x
  obtain ⟨U,r,u,t⟩ := a x
  obtain ⟨V,s,v,w⟩ := b x
  refine ⟨U ⊓ V,⟨r,s⟩,max u v,fun n k => zeroOn_iff.mpr ?_⟩
  intro y j
  let H := DerivedCategory.Plus.homologyFunctor (SheafOfModules.{0} R) 0
  exact Reduction.exact_support (H.homologySequence_exact₂ T e n)
    (zeroOn_iff.mp (t n (by omega)) j.1) (zeroOn_iff.mp (w n (by omega)) j.2)

open ZeroObject in
instance local_tri : (locallyBounded R).IsTriangulated where
  toContainsZero := ⟨⟨0,isZero_zero _,local_of_upper _ 0⟩⟩
  toIsTriangulatedClosed₂ := ObjectProperty.IsTriangulatedClosed₂.mk' local_middle
end Oka.Grauert.Hyper
