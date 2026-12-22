module

public import Oka.HyperCohomologyRank
public import Oka.HyperCartanSerre
public import Oka.HyperSpectralRange

/-! Morse inequalities for hypercohomology from the ordinary cohomology of the cohomology sheaves. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.Hyper
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 154000
open scoped Topology
universe w w'
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {d : ℂ →+* Coeff R ⊤} {M N : SheafOfModules.{0} R}
attribute [local instance] DerivedSections.additive
variable [HasDerivedCategory.{w} (SheafOfModules.{0} R)]
variable (K : DerivedCategory.Plus (SheafOfModules.{0} R))
variable [HasDerivedCategory.{w'} (ModuleCat.{0} (Coeff R ⊤))]
variable (a : IsComplexSpace R d)
open scoped ENat

def sheafSum (d : ℂ →+* Coeff R ⊤) (l n : ℤ) : ℕ :=
  ∑ j ∈ Finset.Icc l n, cohomDim d (coh K j) (n-j).toNat

omit [HasDerivedCategory.{w'} (ModuleCat.{0} (Coeff R ⊤))] in
theorem sheafSum_single (d : ℂ →+* Coeff R ⊤) (l : ℤ) :
    sheafSum K d l l = cohomDim d (coh K l) 0 := by simp [sheafSum]

theorem sheafSum_eq (d : ℂ →+* Coeff R ⊤) (l n : ℤ) :
    Numeric.diagonal (ModuleCat.restrictScalars.{0} d) (sequence (ev R ⊤) K) l n 2 le_rfl =
      sheafSum K d l n := by
  refine Finset.sum_congr rfl fun j hj => ?_
  have g := Finset.mem_Icc.mp hj
  have e := pageTwo (ev R ⊤) K (n-j).toNat j
  rw [Int.toNat_of_nonneg (by omega)] at e
  exact Numeric.size_iso _ e

include a

theorem hyper_morse (l : ℤ) [K.IsGE l] (h : ∀ i, IsCompact (moduleSupport (coh K i)))
    (s : ∀ i, (moduleSupport (coh K i)).Pairwise (fun x z => Disjoint (𝓝 x) (𝓝 z)))
    (t : ∀ i, Coherent R (coh K i)) :
    Numeric.Morse l (sheafSum K d l) (fun n => Module.finrank ℂ ↥(group K d n)) := by
  let F := (ModuleCat.restrictScalars.{0} d)
  let _ := restrict_exact d
  have b : Numeric.Region (sequence (ev R ⊤) K) l :=
    fun i j => spectral_bounds (ev R ⊤) K l 2 i j le_rfl
  have e := (Numeric.stable F).second (ev R ⊤) K
    (fun i j => finite_ordinary a (h j) (s j) (t j) i)
  exact Numeric.spectral_morse F _ l _ _ b e (fun n _ => sheafSum_eq K d l n)
    (fun n _ => ⟨_,⟨convergence (ev R ⊤) K l n⟩,rfl⟩)

theorem hyper_morse_of_t2 [T2Space X] (l : ℤ) [K.IsGE l]
    (h : ∀ i, IsCompact (moduleSupport (coh K i))) (t : ∀ i, Coherent R (coh K i)) :
    Numeric.Morse l (sheafSum K d l) (fun n => Module.finrank ℂ ↥(group K d n)) :=
  hyper_morse K a l h (fun _ _ _ _ _ e => disjoint_nhds_nhds.mpr e) t
end Oka.Grauert.Hyper
