module

public import ANNS.ChapterIII.ChernForwardProbe

/-! # ANNS III.2.107. The transpose identity derived from the compact Green formula -/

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

theorem contract_reverse (φ : 𝓢(H a.val.dim,ℂ)) (j : Slot a.val.dim r k l)
    (u : Tests P p q) (z : a.val.domain) :
    (factor g a.val.e z : ℂ) *
      point g h (W.small.test j).val (T.comm (W.smooth_conj φ) u).val (a.val.e.symm z) =
      ∑ d : RealSlot a.val.dim, (∂_{axis d} φ) z *
        conj (W.contract (fun i ↦ (W.coeff g h T.side d j i).bar) u z) := by
  rw [point_symm,T.comm_point _ _ _ a z,map_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [W.reverse g h _ _ _ _ z,map_mul,map_mul,Complex.conj_ofReal]
  by_cases he : a.val.e.symm z ∈ tsupport W.small.val
  · rw [conj_derivative W φ z he d]
    exact mul_left_comm _ _ _
  · rw [W.small.test_supported j _ _ he,map_zero,map_zero]
    simp

theorem backward (φ : 𝓢(H a.val.dim,ℂ)) (j : Slot a.val.dim r k l) (u : Tests P p q) :
    ⟪embed g h p q u,embed g h p q (T.B (W.probe φ j))⟫_ℂ =
      ⟪read g h W.small.compact W.small.within_base (T.B (W.small.test j))
        (T.b_support (isClosed_tsupport _) _ (W.small.test_supported j))
        (embed g h p q u),φ.toLp 2 MeasureTheory.volume⟫_ℂ +
      ∑ d : RealSlot a.val.dim, ⟪-(∑ i,(W.coeff g h T.side d j i).bar.act
          ((W.frame g h p q).dual i (embed g h p q u))),
        (∂_{axis d} φ).toLp 2 MeasureTheory.volume⟫_ℂ := by
  rw [Window.probe,T.splitB _ (W.smooth_conj φ),W.read_probe g h φ _ (T.b_support (isClosed_tsupport _) _
    (W.small.test_supported j))]
  simp only [inner_neg_left,Finset.sum_neg_distrib,← sub_eq_add_neg]
  congr 1
  rw [embed_inner,l2]
  refine sum_exchange g a _ (point_continuous _ _ _ _) (fun x hx ↦ ?_) _ _ _ _
    (fun d ↦ W.contract_ae g h (fun i ↦ (W.coeff g h T.side d j i).bar) u)
    (fun d ↦ (∂_{axis d} φ).coeFn_toLp 2 MeasureTheory.volume)
    (fun _ hz ↦ T.contract_reverse W φ j u ⟨_,hz⟩)
  exact point_off g h (Or.inl (W.small.test_supported j)) (fun ht ↦ hx (W.small.within_base ht))

end ChernPart

end DisplayProbe

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
