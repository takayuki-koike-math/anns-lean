module

public import ANNS.ChapterIII.HolomorphicDimension

/-! # ANNS III.2.40. Attainment of the global supremum in bounded dimension, in particular for subspaces of a domain -/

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

theorem finite_range (h : IsComplexSpace R) (hn : ∀ p, localDim R p ≤ n) :
    (Set.range (localDim R)).Finite := by
  apply (Set.finite_range (fun i : Fin (n+1) ↦ (i.val : Value))).subset
  rintro _ ⟨p,rfl⟩
  obtain ⟨m,e⟩ := local_finite h p
  have he := hn p
  rw [e] at he
  have hm : m ≤ n := by exact_mod_cast he
  exact ⟨⟨m,Nat.lt_succ_of_le hm⟩,e.symm⟩

theorem maximum (h : IsComplexSpace R) [Nonempty R.space] (hn : ∀ p, localDim R p ≤ n) :
    IsGreatest (Set.range (localDim R)) (dim R) := by
  have : Finite (Set.range (localDim R)) := (finite_range h hn).to_subtype
  have : Nonempty (Set.range (localDim R)) := Set.range_nonempty _ |>.to_subtype
  obtain ⟨p,hp⟩ := Finite.exists_max (fun y : Set.range (localDim R) ↦ y.val)
  have he : p.val = dim R := by
    refine le_antisymm ?_ (iSup_le fun q ↦ hp ⟨_,Set.mem_range_self q⟩)
    obtain ⟨y,hy⟩ := p.property
    exact hy.ge.trans (local_le R y)
  refine ⟨he ▸ p.property,?_⟩
  rintro _ ⟨q,rfl⟩
  exact local_le R q

theorem domain_bound (J : DefiningIdeal (model D)) (p : J.base) :
    localDim J.object p ≤ n :=
  (closed_le J p).trans_eq (chart_dimension D p.val)

theorem domain_max (J : DefiningIdeal (model D)) (hj : LocallyFinitelyGenerated J.asModule)
    [hne : Nonempty J.base] :
    IsGreatest (Set.range (localDim J.object)) (dim J.object) ∧ dim J.object ≤ n :=
  letI : Nonempty J.object.space := hne
  ⟨maximum (J.closed_space (example_2_31_i (example_2_3_domain D)) hj) (domain_bound J),
    iSup_le (domain_bound J)⟩

theorem analytic_max {A : Set (model D).space} (ha : AnalyticSubset (model D) A)
    (hne : A.Nonempty) :
    let J := vanishing (model D) A
    IsGreatest (Set.range (localDim J.object)) (dim J.object) ∧ dim J.object ≤ n := by
  have : Nonempty (vanishing (model D) A).base :=
    Set.Nonempty.to_subtype (by rw [support_vanishing ha]; exact hne)
  exact domain_max _ (finite_vanishing (example_2_31_i (example_2_3_domain D)) ha)

end Dimension

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
