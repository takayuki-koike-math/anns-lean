module

public import Oka.FibreCohomologyBundleRowChange

/-! Ranks and exactness on any further analytic base, including nonreduced test spaces. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology.FibreMap
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 250000
open Transfer Stein AnalyticSheaf AnalyticSpace ComplexStalk StalkModule BaseChange Constructible ResidueRank BundleMap AnalyticFiltration
open scoped ENat
variable {W X Y Z T D : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {M N L K : SheafOfModules.{0} X.R} {P Q A B : SheafOfModules.{0} Y.R}
variable {x : X} {y : Y} {z : Z} {q r : ℕ}
variable {u : M ⟶ N}
attribute [local instance] Projection.pull_additive Projection.image_additive
variable {S : ShortComplex (SheafOfModules.{0} X.R)}
variable {d : T ⟶ W} {b : T ⟶ D} {i : D ⟶ Z} {a' : T ⟶ X}

variable (h : ProperSupport f.base S.X₁) (m : Coherent X.R S.X₁)
variable (l : ProperSupport f.base S.X₂) (n : Coherent X.R S.X₂)
variable (p : ProperSupport f.base S.X₃) (c : Coherent X.R S.X₃)
variable (a : AdaptedComplex f S k) (s : IsPullback j g f k) (o : IsPullback a' b f (i ≫ k))
variable (t : ∀ z : Z, IsReduced (Z.LocalRing z))
include h m l n p c a s o t

theorem AdaptedComplex.universal_free (q : ℕ) :
    FiniteLocallyFree (Y := D) (directComplex a' b S q).homology :=
  ((a.free h m l n p c s t q).pullback i).of_iso (a.homologyIso h m l n p c s o t q)

theorem AdaptedComplex.universal_rank (q : ℕ) (y : D) :
    fibreRank (directComplex a' b S q).homology y = homologyDimension f S (k.base (i.base y)) q :=
  (size_iso (Y := D) (a.homologyIso h m l n p c s o t q).symm y).trans
    ((size_pull i _ y).trans (a.rank h m l n p c s t q _))

theorem AdaptedComplex.universal_exact (q : ℕ) :
    (directComplex a' b S q).Exact ↔
      ∀ y : D, (S.map (functor f q (k.base (i.base y)))).Exact := by
  have E (y : D) : y ∉ moduleSupport (directComplex a' b S q).homology ↔
      (S.map (functor f q (k.base (i.base y)))).Exact := by
    rw [← homology_zero S l n,← a.universal_rank h m l n p c s o t q y]
    exact (LocalRank.size_zero D.T D.scalars _ y D.atlas (RingHom.ext D.reduce_constant)
      (a.universal_free h m l n p c s o t q).coherent.1).symm
  rw [ShortComplex.exact_iff_isZero_homology,Leray.zero_support]
  exact ⟨fun u y => (E y).mp (by rw [u]; exact notMem_empty _),
    fun u => eq_empty_of_forall_notMem fun y => (E y).mpr (u y)⟩

theorem AdaptedComplex.universal_test [PreconnectedSpace Z] [Nonempty D] (q : ℕ) (z : Z) :
    (directComplex a' b S q).Exact ↔ (S.map (functor f q (k.base z))).Exact := by
  rw [a.universal_exact h m l n p c s o t,← a.connected_exact h m l n p c s t q z]
  obtain ⟨y⟩ := (inferInstance : Nonempty D)
  exact ⟨fun e => (a.connected_exact h m l n p c s t q _).mpr (e y),
    fun e _ => (a.connected_exact h m l n p c s t q _).mp e⟩
end Oka.Grauert.AnalyticSpace.Cohomology.FibreMap
