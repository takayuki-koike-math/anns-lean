module

public import Oka.HilbertSamuelCone

/-! The complement of any downward closed multicolumn diagram is a finite union of principal cones. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.HilbertSamuel
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 240000
variable {d r n k : ℕ}
variable {D E : Set (Term d r)} {t u : Term d r}

def cones (F : Set (Term d r)) := ⋃₀ (cone '' F)

theorem cones_insert (F : Set (Term d r)) (t : Term d r) :
    cones (insert t F) = cone t ∪ cones F := by
  simp only [cones,Set.image_insert_eq,Set.sUnion_insert]

theorem cones_empty (d r : ℕ) :
    cones (∅ : Set (Term d r)) = ∅ := by simp [cones]

theorem generated (l : Down D) :
    ∃ F, F.Finite ∧ cones F = Dᶜ := by
  let A := fun i : Fin r => {a : Fin d → ℕ | (i,a) ∉ D}
  choose F f b k using fun i => finite_obstruction (A i)
  let T := fun i => Prod.mk i '' F i
  refine ⟨⋃ i, T i,Set.finite_iUnion (fun i => (f i).image _),?_⟩
  ext x
  obtain ⟨i,a⟩ := x
  constructor
  · rintro ⟨_,⟨t,h,rfl⟩,e⟩ u
    obtain ⟨j,g⟩ := mem_iUnion.mp h
    obtain ⟨v,w,rfl⟩ := g
    have p : i = j := e.1
    subst j
    exact b i w (l i e.2 u)
  intro u
  obtain ⟨v,w,p⟩ := k i a u
  exact ⟨_,⟨(i,v),mem_iUnion.mpr ⟨i,v,w,rfl⟩,rfl⟩,rfl,p⟩

theorem generate_all (d r : ℕ) :
    ∃ F : Set (Term d r), F.Finite ∧ cones F = univ := by
  have h : Down (∅ : Set (Term d r)) := fun _ _ _ _ t => t.elim
  simpa only [Set.compl_empty] using generated h
end Oka.Grauert.HilbertSamuel
