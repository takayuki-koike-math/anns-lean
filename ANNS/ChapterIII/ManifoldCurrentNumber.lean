module

public import ANNS.ChapterIII.LelongManifold

/-! # ANNS III.2.102. Intrinsic Lelong number of the global current from III.2.100 with comparison on every chart -/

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

open Plurisubharmonic Plurisubharmonic.LelongNumber
open Plurisubharmonic.PotentialCurrent (ClosedPositive)
open AnalyticGeometry.Integration.Lelong (CoeffCurrent)

variable {A : Atlas X} {B : Atlas Y} {C : Atlas Z} {F : X → Y} {G : Y → Z}
    {U V W : Opens X} {a b : Chart X} {x : X}
    {u v w : X → WithBot ℝ} {r s : X → ℝ}

namespace Potential

variable {T : Global A}

def currentNumber (T : Global A) (x : X) : ℝ :=
  Quotient.lift (fun P : Data A ↦ 2 * Real.pi * A.lelong (P.function x) x)
    (fun P Q h ↦ congrArg (2 * Real.pi * ·) (lelong_shift ((show Equivalent P Q from h) x))) T

theorem Data.lelong_eq (P : Data A) (p : X) (hx : x ∈ P.domain p) :
    currentNumber P.toGlobal x = 2 * Real.pi * A.lelong (P.function p) x := by
  exact congrArg (2 * Real.pi * ·) (lelong_shift (P.compat x p x (P.center _) hx))

theorem Data.chart_number (P : Data A) (p : X) (hx : x ∈ P.domain p)
    (ha : A.Admits a) (hy : x ∈ a.e.source) :
    currentNumber P.toGlobal x =
      PotentialCurrent.lelong (localCurrent a (P.domain p) (P.function p)) (a.e x) := by
  have hp : PotentialCurrent.HasPotential (localCurrent a (P.domain p) (P.function p))
      (P.function p ∘ a.e.symm) := ⟨(P.valid p).local ha,rfl⟩
  rw [P.lelong_eq p hx,hp.lelong_eq (mem_coords hy hx),lelong_chart ha hy]

theorem number_nonneg (h : A.Pure n) (hn : 0 < n) (T : Global A) (x : X) :
    0 ≤ currentNumber T x := by
  obtain ⟨P,rfl⟩ : ∃ P : Data A,P.toGlobal = T := Quotient.exists_rep T
  let _ : NeZero (A.chart x).dim := ⟨fun e ↦ hn.ne' ((h x).symm.trans e)⟩
  rw [P.lelong_eq x (P.center _)]
  exact mul_nonneg (by positivity)
    (((P.valid x).local (A.admits_chart x)).valid (mem_coords (A.mem x) (P.center _))).nonneg

theorem number_upper (h : A.Pure n) (hn : 0 < n) (T : Global A) :
    UpperSemicontinuous (currentNumber T) := by
  obtain ⟨P,rfl⟩ : ∃ P : Data A,P.toGlobal = T := Quotient.exists_rep T
  intro x b hb
  rw [P.lelong_eq x (P.center _)] at hb
  have hp : 0 < 2 * Real.pi := by positivity
  filter_upwards [(P.domain x).isOpen.mem_nhds (P.center _),
    lelong_upper h hn (P.valid x) (P.center x) _ ((lt_div_iff₀' hp).mpr hb)] with y hy ht
  rw [P.lelong_eq x hy]
  exact (lt_div_iff₀' hp).mp ht

def level (T : Global A) (c : ℝ) := {x | c ≤ currentNumber T x}

theorem level_closed (h : A.Pure n) (hn : 0 < n) (T : Global A) (c : ℝ) :
    IsClosed (level T c) := by
  rw [← isOpen_compl_iff]
  refine isOpen_iff_mem_nhds.mpr fun x hx ↦ ?_
  filter_upwards [number_upper h hn T x c (lt_of_not_ge hx)] with y hy
  exact hy.not_ge

end Potential

end Atlas
end ANNS.ChapterIII.ComplexGeometry
