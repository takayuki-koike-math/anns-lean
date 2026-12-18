module

public import Oka.HyperSpecialBundleRanks

/-! Detection of injectivity and surjectivity by the pointwise kernel and cokernel dimensions of a constant rank arrow. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 105000
open AnalyticSpace BaseChange Constructible ResidueRank BundleMap AnalyticFiltration Generic FibreMap Row
open scoped ENat
attribute [local instance] Projection.pull_additive Projection.image_additive
attribute [local instance] HasDerivedCategory.standard
variable {W X Y Z T D : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {a : T ⟶ X} {b : T ⟶ D} {i : D ⟶ Z}
variable {K L : CochainComplex.Plus (SheafOfModules.{0} X.R)}
open Hyper.Exchange Tensor ComplexStalk StalkModule Hyper.Terms DerivedCategory
attribute [local instance] StalkModule.structureAt
variable (f : X ⟶ Y)
variable (K : CochainComplex.Plus (SheafOfModules.{0} X.R))
variable {f K}
variable (t : ProperTerms f K.obj)
open scoped Topology
open RelativeFlatness
variable {y : Y}
variable {d : T ⟶ W} {z : Z}
attribute [local instance] DerivedSections.additive
open CategoryTheory.Category
variable (p : ∀ r, ProperSupport f.base (K.obj.X r)) (l : ∀ r, Coherent X.R (K.obj.X r))
variable {m n : ℤ}
variable (s : IsPullback j g f k)
variable (o : IsPullback a b f (i ≫ k))
variable (h : SpecialDegree f K k n)

variable {P Q : SheafOfModules.{0} Y.R} {v : P ⟶ Q}

theorem zero_iff_ranks (m : P.IsFiniteType) :
    IsZero P ↔ ∀ y : Y, fibreRank P y = 0 := by
  rw [Leray.zero_support,Set.eq_empty_iff_forall_notMem]
  exact forall_congr' fun y => (LocalRank.size_zero Y.T Y.scalars P y Y.atlas
    (RingHom.ext Y.reduce_constant) m).symm

theorem mono_iff_kernel_ranks (h : ConstantRank (Y := Y) v) :
    Mono v ↔ ∀ y : Y, fibreRank (kernel v) y = 0 := by
  rw [← zero_iff_ranks h.kernel_free.coherent.1]
  exact ⟨fun _ => isZero_kernel_of_mono v,fun e =>
    Abelian.mono_of_kernel_ι_eq_zero v (e.eq_of_src _ _)⟩

theorem epi_iff_cokernel_ranks (h : ConstantRank (Y := Y) v) :
    Epi v ↔ ∀ y : Y, fibreRank (cokernel v) y = 0 := by
  rw [← zero_iff_ranks h.quotient.coherent.1]
  exact ⟨fun _ => isZero_cokernel_of_epi v,fun e =>
    Abelian.epi_of_cokernel_π_eq_zero v (e.eq_of_tgt _ _)⟩

theorem zero_iff_image_ranks (h : ConstantRank (Y := Y) v) :
    v = 0 ↔ ∀ y : Y, fibreRank (Abelian.image v) y = 0 := by
  rw [← zero_iff_ranks h.image.coherent.1]
  constructor
  · intro e
    have l : Abelian.image.ι v = 0 := by
      apply (cancel_epi (Abelian.factorThruImage v)).mp
      rw [Abelian.image.fac,e,Limits.comp_zero]
    apply (IsZero.iff_id_eq_zero _).mpr
    apply (cancel_mono (Abelian.image.ι v)).mp
    rw [id_comp,zero_comp,l]
  · intro w
    exact (Abelian.image.fac v).symm.trans (by rw [w.eq_of_src (Abelian.image.ι v) 0,comp_zero])
end Oka.Grauert.AnalyticSpace.Cohomology
