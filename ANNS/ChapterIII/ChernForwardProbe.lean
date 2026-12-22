module

public import ANNS.ChapterIII.ChernSymbolPair
public import ANNS.ChapterIII.PrincipalContractions

/-! # ANNS III.2.107. The forward coordinate identity including all lower-order terms -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped ComplexOrder ComplexConjugate

variable {P} {b : A.Pure n} (g : Fundamental.Metric b)

namespace Hodge

variable (P) (U : Opens X)

variable {P U}
open MeasureTheory HodgeVolume
variable {K : Set X}

variable (h : P.Metric)

open scoped InnerProductSpace

namespace DisplayProbe

open TensorProduct


open scoped SchwartzMap
open Friedrichs LineDeriv
variable {a : P.Inside ⊤}

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]

namespace ChernPart

variable {g h} {l : ℕ} (T : ChernPart g h p q k l)

variable (W : Window a)

theorem contract_forward (φ : 𝓢(H a.val.dim,ℂ)) (i : Slot a.val.dim r p q)
    (v : Tests P k l) (z : a.val.domain) :
    (factor g a.val.e z : ℂ) *
      point g h (T.comm (W.smooth φ) (W.small.test i)).val v.val (a.val.e.symm z) =
      ∑ d : RealSlot a.val.dim, (∂_{axis d} φ) z *
        conj (W.contract (fun j ↦ W.coeff g h T.side d j i) v z) := by
  rw [T.comm_point _ _ _ a z,Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [W.direct g h _ _ _ _ z]
  by_cases he : a.val.e.symm z ∈ tsupport W.small.val
  · rw [(W.lift_eq φ z.property he).fderiv_eq]
    exact mul_left_comm _ _ _
  · rw [W.small.test_supported i _ _ he,map_zero,map_zero,LinearMap.zero_apply]
    simp

theorem forward (φ : 𝓢(H a.val.dim,ℂ)) (i : Slot a.val.dim r p q) (v : Tests P k l) :
    ⟪embed g h k l v,embed g h k l (T.D (W.probe φ i))⟫_ℂ =
      ⟪read g h W.small.compact W.small.within_base (T.D (W.small.test i))
        (T.d_support (isClosed_tsupport _) _ (W.small.test_supported i))
        (embed g h k l v),φ.toLp 2 MeasureTheory.volume⟫_ℂ +
      ∑ d : RealSlot a.val.dim, ⟪∑ j,(W.coeff g h T.side d j i).act
          ((W.frame g h k l).dual j (embed g h k l v)),
        (∂_{axis d} φ).toLp 2 MeasureTheory.volume⟫_ℂ := by
  rw [Window.probe,T.splitD,W.read_probe g h φ _ (T.d_support (isClosed_tsupport _) _
    (W.small.test_supported i))]
  congr 1
  rw [embed_inner,l2]
  refine sum_exchange g a _ (point_continuous _ _ _ _) (fun x hx ↦ ?_) _ _ _ _
    (fun d ↦ W.contract_ae g h (fun j ↦ W.coeff g h T.side d j i) v)
    (fun d ↦ (∂_{axis d} φ).coeFn_toLp 2 MeasureTheory.volume)
    (fun _ hz ↦ T.contract_forward W φ i v ⟨_,hz⟩)
  exact point_off g h (Or.inl (T.comm_supported _ _ (W.small.test_supported i)))
    (fun ht ↦ hx (W.small.within_base ht))

end ChernPart

end DisplayProbe

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
