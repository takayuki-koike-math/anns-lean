module

public import ANNS.ChapterIII.PshAtlasAgreement

/-! # ANNS III.2.87. Simultaneous extensions and the original structure sheaf. For infinite differentiability we use Cᵏ on open sets. -/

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
namespace Atlas

open ANNS.ChapterIII.Pluriharmonic
open scoped ComplexConjugate

variable {A : Atlas X} {B : Atlas Y} {F : X → Y} {a : Chart X} {b : Chart Y}
  {x : X} {f g : X → ℂ} {h : Y → ℂ} {U V : Set X}

open Plurisubharmonic Metric

variable {u w : X → WithBot ℝ} {v : Y → WithBot ℝ} {d : Chart X} {r : X → ℝ}

open Plurisubharmonic.Strict AnalyticGeometry.Potentials

variable {l : ℕ∞ω}

theorem oka_Ck_psh (ho : IsOpen U) :
    Space.CkPshOn A.oka l r U ↔ A.RealCOn l r U ∧ A.PshOn (Plane.ofReal r) U := by
  constructor
  · intro h
    exact ⟨(oka_Ck ho).mp fun _ hx ↦ (Space.CkPshAt.split (h _ hx)).1,
      oka_psh.mp fun _ hx ↦ (Space.CkPshAt.split (h _ hx)).2⟩
  rintro ⟨hc,hp⟩ x hx
  have ha := A.admits_chart x
  exact ha.germ_back (A.mem x) (open_coords _ ho) (mem_coords (A.mem x) hx)
    ⟨hc.chart ha,psh_coords ha hp⟩

theorem oka_Ck_strict (ho : IsOpen U) :
    Space.CkStrictOn A.oka l r U ↔ A.RealCOn l r U ∧ A.StrictPshOn (Plane.ofReal r) U := by
  constructor
  · intro h
    exact ⟨(oka_Ck ho).mp fun _ hx ↦ (Space.CkStrictAt.split (h _ hx)).1,
      oka_strict.mp fun _ hx ↦ (Space.CkStrictAt.split (h _ hx)).2.1⟩
  rintro ⟨hc,hp⟩ x hx
  have ha := A.admits_chart x
  exact ha.germ_back (A.mem x) (open_coords _ ho) (mem_coords (A.mem x) hx)
    ⟨hc.chart ha,strict_coords ha hp⟩

variable [T2Space X] [SecondCountableTopology X]

theorem space_psh : Space.PshOn (base (example_2_31_i A.manifold)) u U ↔ A.PshOn u U :=
  (same_atlas A).iff_on.trans oka_psh

theorem space_strict :
    Space.StrictPshOn (base (example_2_31_i A.manifold)) u U ↔ A.StrictPshOn u U :=
  (same_atlas A).iff_on.trans oka_strict

theorem space_Ck (ho : IsOpen U) :
    Space.CkOn (base (example_2_31_i A.manifold)) l r U ↔ A.RealCOn l r U :=
  (same_atlas A).iff_on.trans (oka_Ck ho)

theorem space_Ck_psh (ho : IsOpen U) :
    Space.CkPshOn (base (example_2_31_i A.manifold)) l r U ↔
      A.RealCOn l r U ∧ A.PshOn (Plane.ofReal r) U :=
  (same_atlas A).iff_on.trans (oka_Ck_psh ho)

theorem space_Ck_strict (ho : IsOpen U) :
    Space.CkStrictOn (base (example_2_31_i A.manifold)) l r U ↔
      A.RealCOn l r U ∧ A.StrictPshOn (Plane.ofReal r) U :=
  (same_atlas A).iff_on.trans (oka_Ck_strict ho)

end Atlas

end ANNS.ChapterIII.ComplexGeometry
