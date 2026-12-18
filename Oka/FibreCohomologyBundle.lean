module

public import Oka.FibreCohomologyConstructible
public import Oka.GenericCohomologyPieces
public import Oka.BundleMapDimensions

/-! From a constant corank on fibre cohomology to a morphism of locally free direct images. -/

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

theorem bundle_on_base (s : IsPullback j g f k)
    (h : ProperSupport f.base M) (m : Coherent X.R M)
    (a : ∀ z, Generic.OnBase f M k z) (q : ℕ) :
    FiniteLocallyFree (Y := Z) ((image g q).obj ((pull j).obj M)) := by
  have p := proper_module s h
  have c := coherent_pull j m
  refine ⟨on_support g p c q,fun z => ?_⟩
  obtain ⟨_,w⟩ := (Generic.outside g _ z).mp (Generic.OnBase.square h m a s z)
  obtain ⟨_,t⟩ := w q
  exact LocalRank.free_of_near _ _ _ t

structure Adapted (f : X ⟶ Y) (u : M ⟶ N) (k : Z ⟶ Y) : Prop where
  source : ∀ z, Generic.OnBase f M k z
  target : ∀ z, Generic.OnBase f N k z
  locally_constant : IsLocallyConstant (fun z => cokernels f u (k.base z))

variable (h : ProperSupport f.base M) (m : Coherent X.R M)
variable (l : ProperSupport f.base N) (n : Coherent X.R N)
variable (a : Adapted f u k)
include h m l n a

theorem Adapted.corank (s : IsPullback j g f k) (q : ℕ) (z : Z) :
    ResidueRank.corank ((image g q).map ((pull j).map u)) z = cokernels f u (k.base z) q :=
  (comparison s u h m l n (Generic.OnBase.square h m a.source s z)
    (Generic.OnBase.square l n a.target s z) q).symm

theorem Adapted.constant_rank (s : IsPullback j g f k) (t : ∀ z : Z, IsReduced (Z.LocalRing z))
    (q : ℕ) : BundleMap.ConstantRank (Y := Z) ((image g q).map ((pull j).map u)) := by
  apply (BundleMap.constant_iff t (bundle_on_base s h m a.source q)
    (bundle_on_base s l n a.target q)).mpr
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro z
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp a.locally_constant z] with w e
  exact (a.corank h m l n s q w).trans ((congrFun e q).trans (a.corank h m l n s q z).symm)
end Oka.Grauert.AnalyticSpace.Cohomology.FibreMap
