module

public import Oka.FibreCohomologyBundleRowUniversal
public import Oka.FibreCohomologyComplex
public import Oka.BundleMapResidueKernel

/-! An actual comparison isomorphism from the residue of the homology bundle to the homology of fibre cohomology. -/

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

theorem point_iso (h : ProperSupport f.base M) (m : Coherent X.R M)
    (a : ∀ z, Generic.OnBase f M k z) (s : IsPullback j g f k) (q : ℕ) (z : Z) :
    IsIso (pointMap g ((pull j).obj M) q z) :=
  Generic.comparison (proper_module s h) (coherent_pull j m) (pointIn z)
    (fun _ => Generic.OnBase.square h m a s z) q

def AdaptedComplex.fibreIso (h : ProperSupport f.base S.X₁) (m : Coherent X.R S.X₁)
    (l : ProperSupport f.base S.X₂) (n : Coherent X.R S.X₂)
    (p : ProperSupport f.base S.X₃) (c : Coherent X.R S.X₃)
    (a : AdaptedComplex f S k) (s : IsPullback j g f k)
    (q : ℕ) (z : Z) :
    (directComplex j g S q).map (residueFunctor z) ≅ S.map (functor f q (k.base z)) :=
  diagram (S.map (pull j)) (point_iso h m a.left.source s q z)
      (point_iso l n a.left.target s q z) (point_iso p c a.right.target s q z) ≪≫
    (rebaseComplex S s h m l n p c q z).symm

def AdaptedComplex.fibreHomologyIso (h : ProperSupport f.base S.X₁) (m : Coherent X.R S.X₁)
    (l : ProperSupport f.base S.X₂) (n : Coherent X.R S.X₂)
    (p : ProperSupport f.base S.X₃) (c : Coherent X.R S.X₃)
    (a : AdaptedComplex f S k) (s : IsPullback j g f k)
    (t : ∀ z : Z, IsReduced (Z.LocalRing z)) (q : ℕ) (z : Z) :
    (residueFunctor z).obj (directComplex j g S q).homology ≅
      (S.map (functor f q (k.base z))).homology :=
  residueHomologyIso (C := directComplex j g S q) (a.right.constant_rank l n p c s t q) z ≪≫
    ShortComplex.homologyMapIso (a.fibreIso h m l n p c s q z)
end Oka.Grauert.AnalyticSpace.Cohomology.FibreMap
