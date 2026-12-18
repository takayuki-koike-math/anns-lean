module

public import Oka.FibreCohomologyLocalFamilies
public import Oka.FibreCohomologyBundleSpecialization

/-! Complexes with coherent terms, proper termwise support and locally finite projected supports. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology.Row
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 290000
open Transfer Stein AnalyticSheaf AnalyticSpace ComplexStalk StalkModule BaseChange Constructible ResidueRank BundleMap AnalyticFiltration Generic FibreMap
open scoped ENat
variable {W X Y Z T D : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {a : T ⟶ X} {b : T ⟶ D} {i : D ⟶ Z}
variable {ι α : Type} {c : ComplexShape ι} {H : Y → α}
variable {K L : HomologicalComplex (SheafOfModules.{0} X.R) c}
variable {x : X} {y : Y} {z : Z} {q : ℕ}
attribute [local instance] Projection.pull_additive Projection.image_additive

structure ProperTerms (f : X ⟶ Y) (K : HomologicalComplex (SheafOfModules.{0} X.R) c) : Prop where
  proper : ∀ r, ProperSupport f.base (K.X r)
  coherent : ∀ r, Coherent X.R (K.X r)
  locally_finite : LocallyFinite (fun r => projected f (K.X r))

theorem ProperTerms.finite [Finite ι] (h : ∀ r, ProperSupport f.base (K.X r))
    (m : ∀ r, Coherent X.R (K.X r)) : ProperTerms f K :=
  ⟨h,m,locallyFinite_of_finite _⟩

theorem ProperTerms.bounded (h : ∀ r, ProperSupport f.base (K.X r))
    (m : ∀ r, Coherent X.R (K.X r)) {s : Set ι} (u : s.Finite)
    (v : ∀ r ∉ s, IsZero (K.X r)) : ProperTerms f K := by
  refine ⟨h,m,fun y => ⟨univ,univ_mem,u.subset ?_⟩⟩
  rintro r ⟨_,⟨x,t,rfl⟩,_⟩
  by_contra a
  rw [Leray.zero_support.mp (v r a)] at t
  exact notMem_empty _ t

theorem ProperTerms.interval [Preorder ι] [LocallyFiniteOrder ι]
    (h : ∀ r, ProperSupport f.base (K.X r)) (m : ∀ r, Coherent X.R (K.X r))
    (l u : ι) (v : ∀ r ∉ Icc l u, IsZero (K.X r)) : ProperTerms f K :=
  bounded h m (finite_Icc _ _) v

theorem ProperTerms.pullback (t : ProperTerms f K) (s : IsPullback j g f k) :
    ProperTerms g (((pull j).mapHomologicalComplex c).obj K) :=
  ⟨fun r => proper_module s (t.proper r),fun r => coherent_pull j (t.coherent r),
    locally_finite_pull s t.coherent t.locally_finite⟩
end Oka.Grauert.AnalyticSpace.Cohomology.Row
