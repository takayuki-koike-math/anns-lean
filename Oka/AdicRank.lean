module

public import Oka.AdicExtension
public import Oka.AdicDimension

/-! Two-sided bounds for the dimensions of extendable classes, uniform in the cohomology degree. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Adic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Horseshoe
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y} {V W U : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g)
variable {M N : SheafOfModules.{0} R} {L : SheafOfModules.{0} S}
open Cartan Parameter ComplexStalk
variable {z w t : Coeff S ⊤}
variable (M) (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable (l : List (Coeff S ⊤))
variable (a : Atlas A) (b : Atlas B)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (hf : ProperSupport f M) (hM : Coherent R M)
variable (hp : Only D l p) (hc : (D.map ⊤).comp c = b.scalars)


theorem finite_quotient {V W : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ψ : V →ₗ[ℂ] W) (P : Submodule ℂ V) (h : ψ.ker ≤ P) :
    FiniteDimensional ℂ (V ⧸ P) ∧
      Module.finrank ℂ (V ⧸ P) ≤ Module.finrank ℂ ψ.range := by
  have hfin := Module.Finite.of_surjective _ ψ.quotKerEquivRange.symm.surjective
  let π := Submodule.mapQ _ _ (LinearMap.id : V →ₗ[ℂ] V) h
  have he : Function.Surjective π := by
    intro x
    obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact ⟨Submodule.Quotient.mk x,rfl⟩
  exact ⟨Module.Finite.of_surjective _ he,
    (LinearMap.finrank_le_finrank_of_surjective he).trans_eq ψ.quotKerEquivRange.finrank_eq⟩

include a b hf hM hp hc

omit [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem lower_bound {n j : ℕ} (e : Estimate u M c p (mixed l j) (mixed l n)) :
    FiniteDimensional ℂ (residue D c p (Parameter.image u M q) (mixed l n)) ∧
      Module.finrank ℂ (residue D c p (Parameter.image u M q) (mixed l n)) ≤
        Module.finrank ℂ (extendable u M q c p l j) := by
  have := finite_level u M q c p l a b hf hM hp hc j
  let F := (fibreEquiv u M q c p l a hp j).toLinearMap.comp (toCut u q c p M (mixed l j))
  have hk : F.ker ≤ multiples D c p (Parameter.image u M q) (mixed l n) := by
    intro x hx
    exact e.kernel q x ((map_eq_zero_iff _ (fibreEquiv u M q c p l a hp j).injective).mp hx)
  have hle : F.range ≤ extendable u M q c p l j := by
    rintro _ ⟨x,rfl⟩
    exact range_le u M q c p l a hp j ⟨Submodule.Quotient.mk x,rfl⟩
  obtain ⟨h,k⟩ := finite_quotient F _ hk
  exact ⟨h,k.trans (Submodule.finrank_mono hle)⟩

theorem finite_residue (n : ℕ) :
    FiniteDimensional ℂ (residue D c p (Parameter.image u M q) (mixed l n)) := by
  obtain ⟨j,_,e⟩ := estimate u M c p a b hf hM l n
  exact (lower_bound u M q c p l a b hf hM hp hc e).1

theorem sandwich (n : ℕ) :
    ∃ j ≥ n, ∀ k ≥ j, ∀ q : ℕ,
      Module.finrank ℂ (extendable u M q c p l n) ≤
        Module.finrank ℂ (residue D c p (Parameter.image u M q) (mixed l n)) ∧
      Module.finrank ℂ (residue D c p (Parameter.image u M q) (mixed l n)) ≤
        Module.finrank ℂ (extendable u M q c p l k) := by
  obtain ⟨j,hj,e⟩ := estimate u M c p a b hf hM l n
  refine ⟨j,hj,fun k hk q => ?_⟩
  have := finite_residue u M q c p l a b hf hM hp hc n
  obtain ⟨r,hr⟩ := finite_test u M c p l a hp b hf hM n
  rw [(hr r le_rfl q).2]
  exact ⟨LinearMap.finrank_range_le _,(lower_bound u M q c p l a b hf hM hp hc
    (e.deeper (mixed_le l hk))).2⟩
end Oka.Grauert.Adic
