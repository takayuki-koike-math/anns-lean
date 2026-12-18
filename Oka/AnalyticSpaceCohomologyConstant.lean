module

public import Oka.AnalyticSpaceCohomologySpecialization
public import Oka.ClosedFibreConstant
public import Oka.ClosedFibreSimultaneous

/-! For a reduced base, local constancy of the dimensions on the analytic fibres detects local freeness of the higher direct image and bijectivity of specialization. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan BaseSquare TraceChange ComplexStalk StalkModule IdealFamily _root_.Oka.Grauert.Perfect


namespace Cohomology
variable {W X Y Z : AnalyticSpace}
variable (f : X ⟶ Y) (M : SheafOfModules.{0} X.R) (q : ℕ) (y : Y)
variable (h : ProperSupport f.base M) (m : Coherent X.R M)
variable (l : ∀ x, FlatOver f.lift M X.scalars x)

variable (r : ∀ V, Function.Injective (Y.T.map V))
include h m l

theorem of_free (d : ℕ) (e : LocalRank.FreeNear ((image f q).obj M) y d)
    (a : Function.Surjective (beta f M q y)) :
    ∀ᶠ z in 𝓝 y, dimension f M q z = d := by
  rw [dimensions f M h]
  exact ClosedFibre.of_free f.lift Y.scalars X.scalars X.atlas Y.atlas h m
    (RingHom.ext (reduce_constant Y)) l Y.coherent q y e ((good f M q y h).mp a)

include r

theorem constant_iff (d : ℕ) :
    (∀ᶠ z in 𝓝 y, dimension f M q z = d) ↔
      LocalRank.FreeNear ((image f q).obj M) y d ∧ Function.Bijective (beta f M q y) := by
  rw [dimensions f M h,ClosedFibre.universal_iff f.lift Y.scalars X.scalars X.atlas Y.atlas h m
    (RingHom.ext (reduce_constant Y)) l Y.coherent r q y d]
  refine and_congr_right fun _ => ?_
  exact (TraceIdeal.test f.lift q Y.scalars y X.scalars X.atlas Y.atlas h m Y.coherent
    (fun x _ => l x)).symm.trans (((bijective_iff f M q y h m (fun x _ => l x)).trans
      (good f M q y h)).symm)

theorem adjacent :
    (∀ᶠ z in 𝓝 y, dimension f M q z = dimension f M q y) ↔
      Function.Surjective (beta f M q y) ∧ ∀ i, q = i+1 →
        Function.Surjective (beta f M i y) := by
  simp only [dimensions f M h,good f M _ y h]
  exact ClosedFibre.adjacent f.lift Y.scalars X.scalars X.atlas Y.atlas h m
    (RingHom.ext (reduce_constant Y)) l Y.coherent r q y

theorem partial_iff :
    (∀ᶠ z in 𝓝 y, partialEuler (dimension f M) q z = partialEuler (dimension f M) q y) ↔
      Function.Bijective (beta f M q y) := by
  rw [dimensions f M h,bijective_iff f M q y h m (fun x _ => l x),good f M q y h]
  exact ClosedFibre.partial_constant_iff f.lift Y.scalars X.scalars X.atlas Y.atlas h m
    (RingHom.ext (reduce_constant Y)) l Y.coherent r q y

theorem simultaneous :
    (∀ᶠ z in 𝓝 y, ∀ i, dimension f M i z = dimension f M i y) ↔
      ∀ i, Function.Bijective (beta f M i y) := by
  simp only [dimensions f M h,bijective_iff f M _ y h m (fun x _ => l x),good f M _ y h]
  exact (ClosedFibre.simultaneous f.lift Y.scalars X.scalars X.atlas Y.atlas h m
    (RingHom.ext (reduce_constant Y)) l Y.coherent r y).trans
    (TraceChange.simultaneous f.lift Y.scalars y X.scalars X.atlas Y.atlas h m Y.coherent
      (fun x _ => l x))
end Cohomology
end Oka.Grauert.AnalyticSpace
