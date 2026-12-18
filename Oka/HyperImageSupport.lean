module

public import Oka.HyperTotalSupport
public import Oka.HyperLocalAmplitude
public import Oka.SupportDirect

/-! Support of the derived direct image, including a closure bound without properness. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Pretriangulated Triangulated
open scoped Classical
namespace Oka.Grauert.Hyper
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 128000
universe w w'
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y} {σ : Arrow R S f}
variable [HasDerivedCategory.{w} (SheafOfModules.{0} R)]
variable [HasDerivedCategory.{w'} (SheafOfModules.{0} S)]
variable (K : DerivedCategory.Plus (SheafOfModules.{0} R))

theorem image_witness (n : ℤ) (y : Y) (e : y ∈ moduleSupport ((derivedH (direct σ) n).obj K)) :
    ∃ (i : ℤ) (q : ℕ), i + q = n ∧
      y ∈ moduleSupport (((direct σ).rightDerived q).obj (coh K i)) := by
  obtain ⟨l,k⟩ := K.property
  let _ := (DerivedCategory.Plus.isGE_ι_obj_iff K l).mp k
  obtain ⟨i,_,u,h⟩ := support_witness (direct σ) K l n y e
  exact ⟨i,_,by omega,h⟩

theorem image_closure :
    totalSupport ((direct σ).rightDerivedFunctorPlus.obj K) ⊆ closure (f '' totalSupport K) := by
  intro y e
  obtain ⟨n,b⟩ := mem_iUnion.mp e
  obtain ⟨i,q,_,t⟩ := image_witness (σ := σ) K n y b
  exact closure_mono (image_mono (each_support K i)) (support_direct_closure σ _ q t)

theorem image_support (p : ∀ i, ProperSupport f (coh K i)) :
    totalSupport ((direct σ).rightDerivedFunctorPlus.obj K) ⊆ f '' totalSupport K := by
  intro y e
  obtain ⟨n,b⟩ := mem_iUnion.mp e
  obtain ⟨i,q,_,t⟩ := image_witness (σ := σ) K n y b
  exact image_mono (each_support K i) (support_direct σ (p i) q t)

theorem image_compact_of_proper (p : ∀ i, ProperSupport f (coh K i))
    (h : IsCompact (totalSupport K)) (n : ℤ) :
    IsCompact (moduleSupport ((derivedH (direct σ) n).obj K)) := by
  have i := image_support (σ := σ) K p
  exact (h.image f.hom.continuous).of_isClosed_subset (support_closed _)
    ((each_support _ n).trans i)

theorem image_compact [T2Space Y] (h : IsCompact (totalSupport K)) (n : ℤ) :
    IsCompact (moduleSupport ((derivedH (direct σ) n).obj K)) := by
  have c := h.image f.hom.continuous
  have i := image_closure (σ := σ) K
  rw [c.isClosed.closure_eq] at i
  exact c.of_isClosed_subset (support_closed _) ((each_support _ n).trans i)
end Oka.Grauert.Hyper
