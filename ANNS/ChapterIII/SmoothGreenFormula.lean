module

public import ANNS.ChapterIII.SmoothL2Pairing

/-! # ANNS III.2.105. Both formal adjoints by Stokes, when either argument is compactly supported -/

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

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]

/-- Formal adjointness, on smooth forms, as an integral identity. -/
def Formal (g : Fundamental.Metric b) (h : P.Metric) (D B : Module.End ℂ (P.MixedForm ⊤)) :
    Prop :=
  ∀ u v : P.MixedForm ⊤, Compact u ∨ Compact v → l2 g h (B u) v = l2 g h u (D v)

variable [T2Space X]

theorem green (s : Side) (D B : Module.End ℂ (P.MixedForm ⊤))
    (hd : ∀ {K} {v : P.MixedForm ⊤}, Supported v K → IsClosed K → Supported (D v) K)
    (hb : ∀ {K} {v : P.MixedForm ⊤}, Supported v K → IsClosed K → Supported (B v) K)
    (he : ∀ (u v : P.MixedForm ⊤) (a : P.Inside ⊤),
      (part s (h.pair (unstarE g P ⊤ u) v)).val a =
        -(h.pair (starE g P ⊤ (B u)) v).val a + (h.pair (starE g P ⊤ u) (D v)).val a) :
    Formal g h D B := by
  intro u v hc
  have hi : Integrable (point g h (B u) v) (dV g) := by
    apply point_integrable
    exact hc.imp (fun ⟨K,hk,hu⟩ ↦ ⟨K,hk,hb hu hk.isClosed⟩) id
  have hj : Integrable (point g h u (D v)) (dV g) := by
    apply point_integrable
    exact hc.imp id (fun ⟨K,hk,hv⟩ ↦ ⟨K,hk,hd hv hk.isClosed⟩)
  let α := h.pair (unstarE g P ⊤ u) v
  have hs : integral g (part s α) = 0 := by
    rcases hc with ⟨K,hk,hu⟩|⟨K,hk,hv⟩
    · exact stokes_part g s α (Supported.pair h (Or.inl
        (Supported.symbol g hu Natural.unstar))) hk
    · exact stokes_part g s α (Supported.pair h (Or.inr hv)) hk
  have hp (y : X) : value g (part s α) y = -point g h (B u) v y + point g h u (D v) y := by
    obtain ⟨a,ha⟩ := inside P (U := ⊤) (show y ∈ (⊤ : Opens X) from trivial)
    simp only [point,value_eq g _ a ha,localDensity,quotient,α,he,map_add,map_neg,add_div,neg_div]
  rw [integral] at hs
  simp_rw [hp] at hs
  rw [integral_add (f := fun y ↦ -point g h (B u) v y) hi.neg hj,integral_neg,neg_add_eq_zero] at hs
  exact hs

theorem anti_formal : Formal g h (anti P ⊤) (antiDag g h ⊤) :=
  green g h .hol _ _ (fun hu ↦ hu.anti) (fun hu ↦ Supported.antiDag g h hu)
    (hol_green g h)

theorem hol_formal : Formal g h (hol h ⊤) (holDag g P ⊤) :=
  green g h .anti _ _ (fun hu ↦ Supported.hol h hu) (fun hu ↦ Supported.holDag g hu)
    (anti_green g h)

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
