module

public import Oka.CohomologyDoubleFibre

/-! Fibrewise detection of exactness for the outer complex, and a one-point test. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology.Double
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 72000
open Transfer Stein AnalyticSheaf AnalyticSpace ComplexStalk StalkModule BaseChange Constructible ResidueRank BundleMap AnalyticFiltration Generic FibreMap HomologicalComplex Row
open scoped ENat
variable {W X Y Z T D : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {a : T ⟶ X} {b : T ⟶ D} {i : D ⟶ Z}
variable {ι α : Type} {c : ComplexShape ι} {H : Y → α}
variable {τ : Type} {d : ComplexShape τ}
variable {A B : HomologicalComplex (HomologicalComplex (SheafOfModules.{0} X.R) c) d}
variable {x : X} {y : Y} {z : Z} {q : ℕ}
attribute [local instance] Projection.pull_additive Projection.image_additive

theorem zero_iff (t : ProperFamily f A.X) (y : Y) (p : τ) (r : ι) (q : ℕ) :
    sizes f A y p r q = 0 ↔ (vector f A r q y).ExactAt p := by
  let _ : FiniteDimensional ℂ ↥((vector f A r q y).sc p).X₂ :=
    (t.term p).finite_homology y r q
  exact moduleCat_zero ((vector f A r q y).sc p)

variable (u : Good f A k) (s : IsPullback j g f k)
include u s

theorem Good.constant [PreconnectedSpace Z] (z w : Z) :
    sizes f A (k.base z) = sizes f A (k.base w) := by
  funext p r q
  rw [← u.rank s,← u.rank s]
  exact (u.free s p r q).locally_constant.apply_eq_of_preconnectedSpace z w

variable (o : IsPullback a b f (i ≫ k))
include o

theorem Good.off (y : D) (p : τ) (r : ι) (q : ℕ) :
    y ∉ moduleSupport ((higher a b A r q).homology p) ↔
      (vector f A r q (k.base (i.base y))).ExactAt p := by
  rw [← zero_iff u.family,← u.universal_rank s o]
  exact (LocalRank.size_zero D.T D.scalars _ y D.atlas (RingHom.ext D.reduce_constant)
    (u.universal_free s o p r q).coherent.1).symm

theorem Good.exact_iff (p : τ) (r : ι) (q : ℕ) :
    (higher a b A r q).ExactAt p ↔ ∀ y : D, (vector f A r q (k.base (i.base y))).ExactAt p := by
  rw [HomologicalComplex.exactAt_iff_isZero_homology,Leray.zero_support]
  exact ⟨fun e y => (u.off s o y p r q).mp (by rw [e]; exact notMem_empty _),
    fun e => eq_empty_of_forall_notMem fun y => (u.off s o y p r q).mpr (e y)⟩

theorem Good.one_fibre [PreconnectedSpace Z] [Nonempty D] (z : Z) (p : τ) (r : ι) (q : ℕ) :
    (higher a b A r q).ExactAt p ↔ (vector f A r q (k.base z)).ExactAt p := by
  obtain ⟨y⟩ := (inferInstance : Nonempty D)
  have h (w : Z) : (vector f A r q (k.base w)).ExactAt p ↔ (vector f A r q (k.base z)).ExactAt p := by
    rw [← zero_iff u.family,← zero_iff u.family,u.constant s w z]
  exact (u.exact_iff s o p r q).trans ⟨fun e => (h _).mp (e y),fun e _ => (h _).mpr e⟩
end Oka.Grauert.AnalyticSpace.Cohomology.Double
