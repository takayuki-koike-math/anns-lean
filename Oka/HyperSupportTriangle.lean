module

public import Oka.HyperLocalCompact
public import Oka.SupportBoundarySupport

/-! Total cohomological support under isomorphisms, shifts, and distinguished triangles. -/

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
variable {K L : DerivedCategory.Plus (SheafOfModules.{0} R)}

theorem total_iso (e : K ≅ L) : totalSupport K = totalSupport L := by
  unfold totalSupport
  exact iUnion_congr (fun n =>
    Locality.support_iso ((DerivedCategory.Plus.homologyFunctor _ n).mapIso e))

theorem total_shift (r : ℤ) : totalSupport (K⟦r⟧) = totalSupport K := by
  ext x
  simp only [totalSupport,mem_iUnion]
  constructor
  · rintro ⟨n,a⟩
    rw [Locality.support_iso (shiftCoh K r n)] at a
    exact ⟨r+n,a⟩
  · rintro ⟨n,a⟩
    refine ⟨n-r,?_⟩
    rw [Locality.support_iso (shiftCoh K r (n-r)),add_sub_cancel]
    exact a

theorem total_middle (T : Triangle (DerivedCategory.Plus (SheafOfModules.{0} R)))
    (hT : T ∈ distTriang _) :
    totalSupport T.obj₂ ⊆ totalSupport T.obj₁ ∪ totalSupport T.obj₃ := by
  let H := DerivedCategory.Plus.homologyFunctor (SheafOfModules.{0} R) 0
  intro x e
  obtain ⟨n,v⟩ := mem_iUnion.mp e
  by_contra d
  exact Reduction.exact_support (H.homologySequence_exact₂ T hT n)
    (fun a => d (.inl (each_support _ n a)))
    (fun a => d (.inr (each_support _ n a))) v

theorem total_zero (e : IsZero K) : totalSupport K = ∅ := by
  apply eq_empty_of_forall_notMem
  intro x a
  obtain ⟨n,h⟩ := mem_iUnion.mp a
  rw [Leray.zero_support.mp ((Hyper.zero_iff K).mp e n)] at h
  exact h.elim
end Oka.Grauert.Hyper
