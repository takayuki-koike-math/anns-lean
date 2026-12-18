module

public import Oka.HyperLimitSupport
public import Oka.HyperDegenerate

/-! Disjoint supports force the differential to vanish. At isolated stalks passing to homology preserves the support germ. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed
open scoped Classical
namespace Oka.Grauert.Hyper
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 128000
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {M N : SheafOfModules.{0} R}
variable (E : E₂CohomologicalSpectralSequence (SheafOfModules.{0} R))

theorem zero_disjoint (g : M ⟶ N) (h : Disjoint (moduleSupport M) (moduleSupport N)) :
    g = 0 := by
  have z : IsZero (Abelian.image g) := by
    rw [Leray.zero_support]
    exact Set.eq_empty_of_forall_notMem fun _ v => Set.disjoint_left.mp h
      (Parameter.epi_support _ (Abelian.factorThruImage g) v) (mono_support (Abelian.image.ι g) v)
  rw [← Abelian.image.fac g,z.eq_of_src (Abelian.image.ι g) 0,comp_zero]

theorem survives (T : ShortComplex (SheafOfModules.{0} R)) {x : X}
    (l : x ∉ moduleSupport T.X₁) (r : x ∉ moduleSupport T.X₃)
    (h : x ∈ moduleSupport T.X₂) : x ∈ moduleSupport T.homology := by
  have a := ShortComplex.exact_of_f_is_kernel
    (ShortComplex.mk T.iCycles T.g T.iCycles_g) T.cyclesIsKernel
  have b := ShortComplex.exact_of_g_is_cokernel
    (ShortComplex.mk T.toCycles T.homologyπ T.toCycles_comp_homologyπ) T.homologyIsCokernel
  by_contra e
  exact Reduction.exact_support a (Reduction.exact_support b l e) r h

open Pages

theorem disjoint_degeneration {s : ℤ} (t : ∀ p q r : ℤ, 2 ≤ r → s ≤ r →
      Disjoint (moduleSupport ((E.page 2).X (p,q)))
        (moduleSupport ((E.page 2).X (p+r,q+1-r)))) :
    Degenerates E s := by
  intro p q r hr e
  constructor
  · have b := t (p-r) (q+r-1) r hr e
    rw [sub_add_cancel,show q+r-1+1-r = q by omega] at b
    exact zero_disjoint _ (b.mono (page_support E r hr _) (page_support E r hr _))
  · exact zero_disjoint _ ((t p q r hr e).mono (page_support E r hr _) (page_support E r hr _))
end Oka.Grauert.Hyper
