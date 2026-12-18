module

public import ANNS.ChapterIII.RegularDimension

/-! # ANNS III.2.46. Purity for irreducible spaces and the criterion by local components -/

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
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Dimension

open Branches
open scoped ENat

open Components
variable {p q : R.space}

theorem irreducible_iff_connected (h : IsComplexSpace R) :
    GloballyIrreducible R ↔ IsConnected (regularSet R) := by
  constructor
  · intro hi
    have hmax : Maximal (fun A ↦ AnalyticSubset R A ∧ Components.Irreducible R A) univ :=
      ⟨⟨all_analytic R,whole.mpr hi⟩,fun _ _ _ ↦ subset_univ _⟩
    obtain ⟨i,he,_⟩ := (maximal_iff h).mp hmax
    have ee := regular_inter h i
    rw [he,univ_inter] at ee
    rw [ee]
    exact (piece_properties h i).2.1
  intro hc
  apply whole.mp
  have hi := irreducible_closure h (subset_refl (regularSet R)) (regularSet_open R) hc
  rwa [(regularSet_dense h).closure_eq] at hi

theorem pure_iff_components (h : IsComplexSpace R) (hne : Nonempty R.space) :
    Pure R n ↔ ∀ p : R.space, ∀ P : SetGerm R p, Component R p ⊤ P → ofGerm R p P = n := by
  constructor
  · intro hh p P hp
    obtain ⟨y,_,_,he,_⟩ := branch_realized h hp univ_mem
    exact he.symm.trans (hh.2 y)
  intro hd
  refine ⟨hne,fun p ↦ ?_⟩
  obtain ⟨P,hP,he⟩ := (component_max h p).1
  exact he.symm.trans (hd p P hP)

theorem corollary_2_46 (h : IsComplexSpace R) (hi : GloballyIrreducible R) :
    ∃ n : ℕ, Pure R n := by
  have hc := (irreducible_iff_connected h).mp hi
  obtain ⟨p,hp⟩ := hc.nonempty
  obtain ⟨m,hm⟩ := local_finite h p
  refine ⟨m,(pure_iff_components h hi.1).mpr fun x P hx ↦ ?_⟩
  obtain ⟨y,_,hy,he,_⟩ := branch_realized h hx univ_mem
  exact he.symm.trans ((regular_constant subset_rfl hc.isPreconnected hy hp).trans hm)

end Dimension

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
