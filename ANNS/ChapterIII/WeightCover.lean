module

public import ANNS.ChapterIII.WeightTransition
public import ANNS.ChapterIII.WeightCurvature
public import ANNS.ChapterIII.WeightOverlap

/-! # ANNS III.2.104. Testing either curvature sign on a cover of holomorphic frames (p.458) -/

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
    [TopologicalSpace (TotalSpace (H 1) V)]

namespace Presentation

variable (P : Presentation A V 1)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection

namespace Metric

open scoped ComplexOrder ComplexConjugate

variable {L : Presentation A V 1} (h h' : L.Metric) (a b c : L.Display)

open Plurisubharmonic Strict


theorem logTransition_pluri (e : a.base ≤ b.base) :
    Pluriharmonic.On a.domain (h.logTransition a b e).val := by
  intro z hz
  have ht := pluri_chart_on a.admitted (h.weight_shift b a) z
    ⟨hz.1,e (a.from_domain hz),a.from_domain hz⟩
  apply ht.congr
  filter_upwards [a.domain.isOpen.eventually_mem hz] with w hw
  have ha := a.from_domain hw
  rw [Function.comp_apply,h.logTransition_apply a b e ⟨w,hw⟩,h.weight_change a b ha (e ha),
    sub_sub_cancel]

theorem add_shift (d : Chart X) :
    (Plane.ofReal (h.weight b - h.weight a) ∘ d.e.symm) +
      (Plane.ofReal (h.weight a) ∘ d.e.symm) = Plane.ofReal (h.weight b) ∘ d.e.symm := by
  funext z
  change (↑(h.weight b (d.e.symm z) - h.weight a (d.e.symm z)) : WithBot ℝ) +
    ↑(h.weight a (d.e.symm z)) = ↑(h.weight b (d.e.symm z))
  rw [← WithBot.coe_add,sub_add_cancel]

theorem psh_transfer (ha : x ∈ a.base) (hb : x ∈ b.base)
    (hp : A.PshAt (Plane.ofReal (h.weight a)) x) : A.PshAt (Plane.ofReal (h.weight b)) x := by
  obtain ⟨D,hd,hx,hp⟩ := hp
  obtain ⟨E,he,hy,hq⟩ := (h.shifts_psh a b).1 x ⟨ha,hb⟩
  refine ⟨E ∩ D,he.inter hd,⟨hy,hx⟩,?_⟩
  rw [← h.add_shift a b]
  exact (hq.mono inter_subset_left).add (hp.mono inter_subset_right) (he.inter hd)

theorem strict_transfer (ha : x ∈ a.base) (hb : x ∈ b.base)
    (hp : A.StrictPshAt (Plane.ofReal (h.weight a)) x) :
    A.StrictPshAt (Plane.ofReal (h.weight b)) x := by
  obtain ⟨E,he,hy,hq⟩ := (h.shifts_psh a b).1 x ⟨ha,hb⟩
  unfold StrictPshAt StrictIn at hp ⊢
  rw [← h.add_shift a b]
  exact hp.add hq he hy

theorem semipositive_iff_cover :
    (∀ b,h.SemipositiveCurvature b) ↔
      ∀ x : X,∃ a : L.Display,x ∈ a.base ∧ A.PshAt (Plane.ofReal (h.weight a)) x := by
  constructor
  · intro hc x
    obtain ⟨a,hx⟩ := L.displays_cover x
    exact ⟨a,hx,(h.psh_iff_curvature a).mpr (hc a) _ hx⟩
  intro hp b
  apply (h.psh_iff_curvature b).mp
  intro x hx
  obtain ⟨a,ha,he⟩ := hp x
  exact h.psh_transfer a b ha hx he

theorem positive_iff_cover :
    (∀ b,h.PositiveCurvature b) ↔
      ∀ x : X,∃ a : L.Display,x ∈ a.base ∧ A.StrictPshAt (Plane.ofReal (h.weight a)) x := by
  constructor
  · intro hc x
    obtain ⟨a,hx⟩ := L.displays_cover x
    exact ⟨a,hx,(h.strict_iff_curvature a).mpr (hc a) _ hx⟩
  intro hp b
  apply (h.strict_iff_curvature b).mp
  intro x hx
  obtain ⟨a,ha,he⟩ := hp x
  exact h.strict_transfer a b ha hx he

end Metric

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
