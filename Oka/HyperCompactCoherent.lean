module

public import Oka.HyperLimitSupport
public import Oka.HyperCharacteristic

/-! Coherent sheaves with compact support are stable under kernels, cokernels, extensions and homology. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.Hyper
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 129000
open scoped Topology
universe w w'
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {d : ℂ →+* Coeff R ⊤} {M N : SheafOfModules.{0} R}
attribute [local instance] DerivedSections.additive
variable (a : IsComplexSpace R d)
open scoped ENat
variable {S : ShortComplex (SheafOfModules.{0} R)}

def CompactCoherent (M : SheafOfModules.{0} R) : Prop :=
  Coherent R M ∧ IsCompact (moduleSupport M)

theorem CompactCoherent.iso (e : M ≅ N) (t : CompactCoherent M) : CompactCoherent N :=
  ⟨coherent_via_iso e.symm t.1,Locality.support_iso e ▸ t.2⟩

theorem CompactCoherent.left (e : S.ShortExact) (b : CompactCoherent S.X₂)
    (c : CompactCoherent S.X₃) : CompactCoherent S.X₁ := by
  have := e.mono_f
  have k := kernel_coherent S.g b.1 c.1
  exact ⟨coherent_via_iso (IsLimit.conePointUniqueUpToIso e.fIsKernel (kernelIsKernel S.g)) k,
    b.2.of_isClosed_subset (support_closed _) (mono_support S.f)⟩

include a in
theorem stable_compact : Stable (CompactCoherent (R := R)) where
  zero h := ⟨a.stable_coherent.zero h,by rw [Leray.zero_support.mp h]; exact isCompact_empty⟩
  of_iso e h := h.iso e.symm
  kernel f b c := ⟨a.stable_coherent.kernel f b.1 c.1,
    b.2.of_isClosed_subset (support_closed _) (mono_support (kernel.ι f))⟩
  cokernel f b c := ⟨a.stable_coherent.cokernel f b.1 c.1,
    c.2.of_isClosed_subset (support_closed _) (Parameter.epi_support _ (cokernel.π f))⟩
  extension T e b c := ⟨a.stable_coherent.extension T e b.1 c.1,
    by rw [support_shortExact_eq T e]; exact b.2.union c.2⟩
end Oka.Grauert.Hyper
