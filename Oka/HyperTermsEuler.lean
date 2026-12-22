module

public import Oka.HyperSheafAdditive
public import Oka.HyperInvariantEuler

/-! The Euler characteristic of hypercohomology is the alternating sum of those of the terms, for finite cochain complexes. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.Hyper
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 146000
open scoped Topology
universe w w'
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {d : ℂ →+* Coeff R ⊤} {M N : SheafOfModules.{0} R}
attribute [local instance] DerivedSections.additive
variable [HasDerivedCategory.{w} (SheafOfModules.{0} R)]
variable [HasDerivedCategory.{w'} (ModuleCat.{0} (Coeff R ⊤))]
variable (a : IsComplexSpace R d)
variable [T2Space X]
open AnalyticSpace.Cohomology.Double

omit [HasDerivedCategory.{w} (SheafOfModules.{0} R)]
    [HasDerivedCategory.{w'} (ModuleCat.{0} (Coeff R ⊤))] in
theorem chi_invariant (a : IsComplexSpace R d) :
    Numeric.AdditiveInvariant CompactCoherent (sheafChi d) where
  toStable := stable_compact a
  iso := sheafChi_iso d
  vanishes := sheafChi_zero d
  add e l r := sheafChi_add a e l r

variable (L : CochainComplex.Plus (SheafOfModules.{0} R))
variable {F : Finset ℤ} (z : ∀ i ∉ F, IsZero (L.obj.X i))
include z

omit [HasDerivedCategory.{w'} (ModuleCat.{0} (Coeff R ⊤))] [T2Space X] in
theorem finite_upper :
    ∃ u : ℤ, (DerivedCategory.Plus.Q.obj L).IsLE u := by
  obtain ⟨u,h⟩ := F.bddAbove
  refine ⟨u,(DerivedCategory.Plus.isLE_ι_obj_iff _ _).mp ((DerivedCategory.isLE_iff _ _).mpr ?_)⟩
  intro i g
  have p : IsZero (L.obj.X i) := z i (fun e => g.not_ge (h e))
  have e : L.obj.ExactAt i :=
    (HomologicalComplex.exactAt_iff _ _).mpr (ShortComplex.exact_of_isZero_X₂ _ p)
  exact e.isZero_homology.of_iso (termIso L i)

include a in
theorem terms_euler (t : ∀ i, CompactCoherent (L.obj.X i)) :
    eulerChar (DerivedCategory.Plus.Q.obj L) d = weightSum sign (fun i => sheafChi d (L.obj.X i)) := by
  obtain ⟨u,h⟩ := finite_upper L z
  have p := (stable_compact a).terms L t
  rw [characteristic _ a u (fun i => (p i).2)
    (fun _ _ _ _ _ e => disjoint_nhds_nhds.mpr e) (fun i => (p i).1)]
  refine Eq.trans ?_ ((chi_invariant a).euler t z int_up).symm
  exact congrArg (weightSum sign) (funext fun i => sheafChi_iso d (termIso L i))
end Oka.Grauert.Hyper
