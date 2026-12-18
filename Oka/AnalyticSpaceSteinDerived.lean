module

public import Oka.AnalyticSpaceSteinUniversal
public import Oka.FibreStalkSupport
public import Oka.OpenSupportEquality
public import Oka.AnalyticSpaceGrauert

/-! Finite pushforward computes all higher direct images in a Stein factorization, with stalk and support formulas. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart


namespace IsSteinFactorization
variable {W X Y Z : AnalyticSpace}
variable {q : X ⟶ W} {k : W ⟶ Y} {f : X ⟶ Y}
variable (h : IsSteinFactorization f q k)
variable (M : SheafOfModules.{0} X.R) (n : ℕ)

open ComplexStalk

def derived : push k.lift.σ ((image q n).obj M) ≅ (image f n).obj M := by
  let J := injectiveResolution M
  let c := ComplexShape.up ℕ
  let K := ((direct q.lift.σ).mapHomologicalComplex c).obj J.cocomplex
  haveI := preserves_homology k.lift.σ h.finite
  let a : direct q.lift.σ ⋙ direct k.lift.σ ≅ direct (q ≫ k).lift.σ := Iso.refl _
  let t := Functor.mapHomologicalComplexCompIso a c
  exact (direct k.lift.σ).mapIso (J.isoRightDerivedObj (direct q.lift.σ) n) ≪≫
    ((K.sc n).mapHomologyIso (direct k.lift.σ)).symm ≪≫
    (HomologicalComplex.homologyFunctor _ c n).mapIso (t.app J.cocomplex) ≪≫
    (J.isoRightDerivedObj _ n).symm ≪≫
    eqToIso (congrArg (fun u : X ⟶ Y => (image u n).obj M) h.factor)

def stalks (y : Y) :
    G Y.scalars ((image f n).obj M) y ≃ₗ[ℂ]
      (∀ z : Fiber k.base y, G W.scalars ((image q n).obj M) z.val) :=
  (FibreStalk.via Y.scalars y (h.derived M n).symm).trans
    (FibreStalk.equivalence k.lift.σ Y.scalars W.scalars _
      (RingHom.ext k.constants) h.finite y)

include h

theorem support : moduleSupport ((image f n).obj M) =
    k.base '' moduleSupport ((image q n).obj M) := by
  rw [← Locality.support_iso (h.derived M n)]
  exact FibreStalk.support _ Y.scalars _ h.finite

theorem vanishing (V : Opens Y) :
    ZeroOn ((image f n).obj M) V ↔ ZeroOn ((image q n).obj M) (pre k.base V) := by
  rw [← FibreStalk.push_zero_iff k.lift.σ Y.scalars _ h.finite V]
  exact ⟨fun v => ZeroOn.iso (h.derived M n) v,
    fun v => ZeroOn.iso (h.derived M n).symm v⟩

theorem coherent (m : Coherent X.R M) : Coherent W.R ((image q n).obj M) :=
  grauert q h.projection.proper m n
end IsSteinFactorization
end Oka.Grauert.AnalyticSpace
