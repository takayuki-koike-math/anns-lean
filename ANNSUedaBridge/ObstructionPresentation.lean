module

public import ANNSUedaBridge.ObstructionError

/-! # ANNS IV.6.8. A class in H¹ independent of both the cover and the local lifts. -/

@[expose] public section
open Set Filter Function CategoryTheory
open scoped Topology Manifold ContDiff
open Ueda Ueda.Geometry Ueda.Formal TopologicalSpace
namespace ANNS.ChapterIV.SmoothCurve
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}


open ANNS.ChapterIV.GermCohomology
namespace Line
variable {m n : ℕ} {I J K H : Type} {U : J → Set X} {P : Line U}

open InfinitesimalLayer
variable {s : P.JetSection C n}

/-- A covering by local lifts of one fixed section of the lower order. -/
structure Presentation (s : P.JetSection C n) (I : Type) where
  domain : I → Opens C
  total : iSup domain = ⊤
  lift : ∀ i,LocalLift s (domain i)

namespace Presentation
variable {I K : Type} (L : Presentation s I) (M : Presentation s K)

def cycle : Cycle (degree C n) L.domain where
  total := L.total
  val i j := (L.lift i).error (L.lift j)
  regular i j := ((L.lift i).difference (L.lift j) inf_le_left inf_le_right).property
  add i j k := (L.lift i).error_add (L.lift j) (L.lift k)

def obs : (degree C n).HOne := L.cycle.cohomology

theorem independent : L.obs = M.obs := by
  let W (i : I × K) := L.domain i.1 ⊓ M.domain i.2
  have hw : iSup W = ⊤ := by
    apply top_unique
    intro p _
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (show p ∈ iSup L.domain by rw [L.total]; trivial)
    obtain ⟨j,hj⟩ := Opens.mem_iSup.mp (show p ∈ iSup M.domain by rw [M.total]; trivial)
    exact Opens.mem_iSup.mpr ⟨(i,j),hi,hj⟩
  refine (L.cycle.eq_iff M.cycle hw ⟨Prod.fst,fun _ => inf_le_left⟩
    ⟨Prod.snd,fun _ => inf_le_right⟩).mpr ?_
  refine ⟨fun i => (M.lift i.2).difference (L.lift i.1) inf_le_right inf_le_left,?_⟩
  intro i j p hi hj
  have e := ((M.lift i.2).error_add (L.lift i.1) (L.lift j.1) p hi.2 hi.1 hj.1).trans
    ((M.lift i.2).error_add (M.lift j.2) (L.lift j.1) p hi.2 hj.2 hj.1).symm
  apply sub_eq_sub_iff_add_eq_add.mpr
  exact (add_comm _ _).trans (e.trans (add_comm _ _))

end Presentation
end Line

end
end ANNS.ChapterIV.SmoothCurve
