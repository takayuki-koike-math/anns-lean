module

public import Oka.FibreCohomologyBundleUniversal
public import Oka.FibreCohomologyBundleExact

/-! Comparison isomorphisms of the entire direct image row and its middle homology over arbitrary bases. -/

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

def AdaptedComplex.rowIso (h : ProperSupport f.base S.X₁) (m : Coherent X.R S.X₁)
    (l : ProperSupport f.base S.X₂) (n : Coherent X.R S.X₂)
    (p : ProperSupport f.base S.X₃) (c : Coherent X.R S.X₃)
    (a : AdaptedComplex f S k) (s : IsPullback j g f k) (o : IsPullback a' b f (i ≫ k))
    (q : ℕ) :
    (directComplex j g S q).map (pull i) ≅ directComplex a' b S q := by
  have sq := o.of_right' s
  let h₁ := a.left.change h m l n s sq q
  let h₂ := a.right.change l n p c s sq q
  have e : (directComplex j g S q).map (pull i) ≅ directComplex _ b S q :=
    ShortComplex.isoMk h₁.left h₁.right h₂.right h₁.comm.symm h₂.comm.symm
  rw [IsPullback.lift_fst] at e
  exact e

def AdaptedComplex.homologyIso (h : ProperSupport f.base S.X₁) (m : Coherent X.R S.X₁)
    (l : ProperSupport f.base S.X₂) (n : Coherent X.R S.X₂)
    (p : ProperSupport f.base S.X₃) (c : Coherent X.R S.X₃)
    (a : AdaptedComplex f S k) (s : IsPullback j g f k) (o : IsPullback a' b f (i ≫ k))
    (t : ∀ z : Z, IsReduced (Z.LocalRing z)) (q : ℕ) :
    (pull i).obj (directComplex j g S q).homology ≅ (directComplex a' b S q).homology :=
  BundleMap.homologyIso (C := directComplex j g S q) (a.right.constant_rank l n p c s t q) i ≪≫
    ShortComplex.homologyMapIso (a.rowIso h m l n p c s o q)
end Oka.Grauert.AnalyticSpace.Cohomology.FibreMap
