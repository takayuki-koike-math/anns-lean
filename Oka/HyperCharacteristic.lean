module

public import Oka.HyperEuler
public import Oka.CohomologyDoubleTotal
public import Oka.AlternatingNumbers

/-! Intrinsic Euler characteristics and the formula in terms of cohomology sheaves, independent of a truncation bound. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.Hyper
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 173000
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
open AnalyticSpace.Cohomology.Double

def sheafChi (d : ℂ →+* Coeff R ⊤) (M : SheafOfModules.{0} R) : ℤ :=
  Curve.alternating (cohomDim d M)

def eulerChar (d : ℂ →+* Coeff R ⊤) : ℤ :=
  weightSum sign (fun i => (Module.finrank ℂ ↥(group K d i) : ℤ))

omit [HasDerivedCategory.{w} (SheafOfModules.{0} R)]
    [HasDerivedCategory.{w'} (ModuleCat.{0} (Coeff R ⊤))] in
theorem sheafChi_zero (d : ℂ →+* Coeff R ⊤) (h : IsZero M) : sheafChi d M = 0 := by
  apply finsum_eq_zero_of_forall_eq_zero
  intro i
  simp only [cohomDim_zero d h,Nat.cast_zero,mul_zero]

include a

omit [HasDerivedCategory.{w} (SheafOfModules.{0} R)]
    [HasDerivedCategory.{w'} (ModuleCat.{0} (Coeff R ⊤))] in
theorem sheafChi_eq (h : IsCompact (moduleSupport M))
    (s : (moduleSupport M).Pairwise (fun x z => Disjoint (𝓝 x) (𝓝 z))) (t : Coherent R M)
    {k : ℕ} (v : ∀ x, a.moduleDim M x ≤ k) :
    sheafChi d M = Numeric.alternating k (cohomDim d M) :=
  Curve.alternating_eq (fun _ e => cohomDim_vanish a h s t v e)

theorem eulerChar_eq (l u : ℤ) [K.IsGE l] [K.IsLE u]
    (h : ∀ i, IsCompact (moduleSupport (coh K i)))
    (s : ∀ i, (moduleSupport (coh K i)).Pairwise (fun x z => Disjoint (𝓝 x) (𝓝 z)))
    (t : ∀ i, Coherent R (coh K i))
    {k : ℕ} (v : ∀ j x, a.moduleDim (coh K j) x ≤ k) :
    eulerChar K d = Numeric.euler l (u+k) (fun n => Module.finrank ℂ ↥(group K d n)) := by
  apply weightSum_eq
  intro i e
  rw [Finset.mem_Icc] at e
  have z : IsZero ((sections R i).obj K) := by
    rcases lt_or_ge i l with p|p
    · exact Hyper.below (ev R ⊤) K l i p
    · exact compact_upper K a u i h s t (fun j _ => v j) (by omega)
  have g : Module.finrank ℂ ↥(group K d i) = 0 := Numeric.size_zero (ModuleCat.restrictScalars.{0} d) z
  exact_mod_cast g

theorem characteristic (u : ℤ) [K.IsLE u] (h : ∀ i, IsCompact (moduleSupport (coh K i)))
    (s : ∀ i, (moduleSupport (coh K i)).Pairwise (fun x z => Disjoint (𝓝 x) (𝓝 z)))
    (t : ∀ i, Coherent R (coh K i)) :
    eulerChar K d = weightSum sign (fun i => sheafChi d (coh K i)) := by
  obtain ⟨l,p⟩ := K.property
  let _ := (DerivedCategory.Plus.isGE_ι_obj_iff K l).mp p
  obtain ⟨k,v⟩ := compact_dimension K a u h t
  have z : ∀ i ∉ Finset.Icc l u, sheafChi d (coh K i) = 0 := by
    intro i e
    rw [Finset.mem_Icc] at e
    apply sheafChi_zero
    rcases lt_or_ge i l with q|q
    · exact K.isZero_homology_of_isGE l i q
    · exact K.isZero_homology_of_isLE u i (by omega)
  rw [eulerChar_eq K a l u h s t v,hyper_euler K a l u h s t v,weightSum_eq sign z]
  exact Finset.sum_congr rfl fun j _ => congrArg _ (sheafChi_eq a (h j) (s j) (t j) (v j)).symm
end Oka.Grauert.Hyper
