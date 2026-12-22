module

public import Oka.HyperTermGrauert
public import Oka.BundleMapDimensions
public import Oka.BundleMapDetection

/-! An extension of two finite locally free sheaves is finite locally free, including over a nonreduced base. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 120000
open AnalyticSpace BaseChange Tensor BundleMap ComplexStalk StalkModule LocalRank
attribute [local instance] StalkModule.structureAt Projection.pull_additive
variable {Y : AnalyticSpace} {S : ShortComplex (SheafOfModules.{0} Y.R)}

theorem free_middle_aux {R M N P : Type} [CommRing R]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup P] [Module R M] [Module R N] [Module R P]
    [Module.Free R M] [Module.Free R P] (f : M →ₗ[R] N) (g : N →ₗ[R] P)
    (a : Function.Injective f) (b : Function.Surjective g) (h : Function.Exact f g) :
    Module.Free R N := by
  obtain ⟨v,hv⟩ := Module.projective_lifting_property g LinearMap.id b
  let u := h.splitSurjectiveEquiv a ⟨v,hv⟩
  exact Module.Free.of_equiv u.val.symm

theorem free_middle (s : S.ShortExact)
    (l : FiniteLocallyFree (Y := Y) S.X₁) (r : FiniteLocallyFree (Y := Y) S.X₃) :
    FiniteLocallyFree (Y := Y) S.X₂ := by
  refine ⟨(IsComplexSpace.of_space Y).stable_coherent.extension _ s l.coherent r.coherent,?_⟩
  intro y
  have := s.mono_f
  have := s.epi_g
  let _ : Module.Free (Y.LocalRing y) (G Y.scalars S.X₁ y) := l.free _
  let _ : Module.Free (Y.LocalRing y) (G Y.scalars S.X₃ y) := r.free _
  exact free_middle_aux (homAt S.f y) (homAt S.g y)
    (ComplexStalk.injective _ _ _) (ComplexStalk.onto _ _ _) (ComplexStalk.exact _ _ s.exact)

theorem free_zero {M : SheafOfModules.{0} Y.R} (h : IsZero M) :
    FiniteLocallyFree (Y := Y) M :=
  FiniteLocallyFree.of_zero ((IsComplexSpace.of_space Y).stable_coherent.zero h) h

theorem rank_middle (s : S.ShortExact)
    (l : FiniteLocallyFree (Y := Y) S.X₁) (r : FiniteLocallyFree (Y := Y) S.X₃) (y : Y) :
    fibreRank S.X₂ y = fibreRank S.X₁ y + fibreRank S.X₃ y :=
  BundleMap.rank_add (u := S.f) (v := S.g) (e := S.zero)
    s (free_middle s l r).coherent.1 (r.flat y)
end Oka.Grauert.AnalyticSpace.Cohomology
