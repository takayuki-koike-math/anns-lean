module

public import ANNSUedaBridge.FormalIVSignCells
public import ANNSUedaBridge.FormalIVFrisch
public import ANNS.ChapterIII.EmptyGerm

/-! # ANNS IV.2.14. Comparison with semianalyticity as defined in the notes -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Filter Topology
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open ANNS.ChapterIV.JetTopology
open FormalPrinciple.Change

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option Elab.async false

namespace Frisch
variable {R : LocRingSpC} {K : Set R.space} {x y : R.space}
variable {U V W : Opens R.space} {m n : ℕ} {I : Type}

open Along Branches

/-- At every point, use a local closed presentation and a finite union
of loci of equalities and strict inequalities. -/
def LocalSystems (R : LocRingSpC) (K : Set R.space) : Prop :=
  ∀ x : R.space, ∃ P : QuotientPatch R x, FiniteUnionAt (drawn P K) P.center.val.val

theorem LocalSystems.semi (s : LocalSystems R K) : Semianalytic R K := by
  intro x _
  obtain ⟨P,p⟩ := s x
  exact ⟨P,p.signs⟩

theorem Semianalytic.at_all (s : Semianalytic R K) (h : IsComplexSpace R) (c : IsClosed K)
    (x : R.space) : SemianalyticAt R K x := by
  by_cases t : x ∈ K
  · exact s x t
  apply analytic_semi h
  have e : setGerm R x K = setGerm R x ∅ := by
    apply setGerm_eq.mpr
    filter_upwards [c.isOpen_compl.mem_nhds t] with y hy
    exact iff_of_false hy (notMem_empty _)
  rw [e]
  exact analytic_bot h x

theorem Semianalytic.localSystems (s : Semianalytic R K) (h : IsComplexSpace R) (c : IsClosed K) :
    LocalSystems R K := by
  intro x
  obtain ⟨P,p⟩ := s.at_all h c x
  exact ⟨P,p.finiteUnion⟩

theorem systems_iff (h : IsComplexSpace R) (c : IsClosed K) :
    LocalSystems R K ↔ Semianalytic R K :=
  ⟨LocalSystems.semi,fun s => s.localSystems h c⟩

theorem LocalSystems.finite {h : IsComplexSpace R} (s : LocalSystems R K)
    (k : Near.SteinAround h K) : IsNoetherianRing (Near.Sec R K) := frisch k s.semi

end Frisch

end ANNS.ChapterIV.SteinLimit
