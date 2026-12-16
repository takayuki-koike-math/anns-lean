module

public import Oka.GenerationComparison
public import Oka.PrincipalCancellation
public import Oka.GenerationConvex

/-! Global lifting and invariance of positive cohomology after imposing coherent conditions outside the exceptional locus. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Generation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan FibrePairs Thickening
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable {x y : X} {Z K L : Set X} {E : Set Y} {V W : Opens Y} {U P Q : Opens X}
variable {I : Type} [Fintype I]
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (b : Atlas B) (H : IsStein B)
variable (hf : ProperSupport f M) (hM : Coherent R M)
variable (hN : Coherent R N) (e : M ⟶ N) [Epi e]
variable (sep : Disjoint (moduleSupport N) (exceptional f (moduleSupport M)))

include u a b H hf hM e hN sep

theorem sections : Function.Surjective (action e ⊤) :=
  (direct_iff u a b H hf hM (hf.mono (Parameter.epi_support M e)) hN e).mp
    (epi u.σ hf e sep)

omit hM in
theorem acyclic (q : ℕ) :
    Subsingleton ((under N).H (q+1)) :=
  (Leray.vanishing_iff _ u a b H (hf.mono (Parameter.epi_support M e)) hN).mpr
    (higher_zero u.σ hf e sep q)

theorem invariance (q : ℕ) :
    Function.Bijective (Sheaf.H.map (Canonical.mapAb (kernel.ι e)) (q+1)) :=
  (derived_iso u a b H (hf.mono (Principal.support_kernel e)) (kernel_coherent e hM hN)
    hf hM (kernel.ι e) _).mp (kernel_iso u.σ hf e sep q)

omit hf sep in
theorem proper_sections (h : IsProperMap f)
    (d : Disjoint (moduleSupport N) (Leray.exceptionalSet A)) :
    Function.Surjective (action e ⊤) :=
  sections u a b H (properSupport_of_proper h M) hM hN e
    (d.mono_right ((monotone (subset_univ _)).trans (exceptional_subset a b g h)))
end Oka.Grauert.Generation
