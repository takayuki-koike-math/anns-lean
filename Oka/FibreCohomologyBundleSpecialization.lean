module

public import Oka.FibreCohomologyBundleFibre

/-! Fibre specialization of the homology bundle after a possibly nonreduced further base change. -/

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
include h m l n p c

theorem AdaptedComplex.restrict (a : AdaptedComplex f S k) (i : D ⟶ Z) :
    AdaptedComplex f S (i ≫ k) :=
  ⟨a.left.restrict h m l n i,a.right.restrict l n p c i⟩

def AdaptedComplex.universalFibreIso (h : ProperSupport f.base S.X₁) (m : Coherent X.R S.X₁)
    (l : ProperSupport f.base S.X₂) (n : Coherent X.R S.X₂)
    (p : ProperSupport f.base S.X₃) (c : Coherent X.R S.X₃)
    (a : AdaptedComplex f S k) (s : IsPullback j g f k) (o : IsPullback a' b f (i ≫ k))
    (t : ∀ z : Z, IsReduced (Z.LocalRing z)) (q : ℕ) (y : D) :
    (residueFunctor y).obj (directComplex a' b S q).homology ≅
      (S.map (functor f q (k.base (i.base y)))).homology :=
  residueHomologyIso (C := directComplex a' b S q)
      (a.right.universal_rank l n p c s o t q) y ≪≫
    ShortComplex.homologyMapIso ((a.restrict h m l n p c i).fibreIso h m l n p c o q y)
end Oka.Grauert.AnalyticSpace.Cohomology.FibreMap
