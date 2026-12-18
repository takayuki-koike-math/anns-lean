module

public import ANNS.ChapterIII.SpaceAnalyticSet

/-! # ANNS III.2.37. Pullbacks, local equations, support and closedness in complex spaces -/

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

theorem analytic_zeroSet (s : Fin m → Sections R.space ⊤) :
    AnalyticSubset R (ZeroSet (R := R) s) :=
  fun _ ↦ ⟨⊤,trivial,m,s,fun y ↦ zeros_iff s y.property⟩

theorem analytic_support (J : DefiningIdeal R) (h : LocallyFinitelyGenerated J.asModule) :
    AnalyticSubset R J.support := by
  intro p
  obtain ⟨V,hv,n,s,hs⟩ := h p
  exact ⟨V,hv,n,fun i ↦ (s i).val,J.support_eqns s hs⟩

theorem analytic_preimage {E : Set T.space} (h : AnalyticSubset T E) (f : R ⟶ T) :
    AnalyticSubset R (f.val.base ⁻¹' E) := by
  intro p
  obtain ⟨V,hv,m,s,hs⟩ := h (f.val.base p)
  refine ⟨(Opens.map f.val.base).obj V,hv,m,fun i ↦ f.val.c.app (op V) (s i),fun y ↦ ?_⟩
  exact (hs ⟨f.val.base y.val,y.property⟩).trans
    (forall_congr' fun i ↦ iff_of_eq (congrArg (· = 0)
      (LocRingSpC.remark_3_95 f y (s i)).symm))

theorem support_vanishing (h : AnalyticSubset R A) : (vanishing R A).support = A := by
  ext p
  rw [DefiningIdeal.mem_support_iff]
  constructor
  · intro hp
    obtain ⟨V,hv,m,s,hs⟩ := h p
    refine (hs ⟨p,hv⟩).mpr fun i ↦ hp V hv (s i) ?_
    exact (vanishing_iff _).mpr fun y hy ↦ (hs y).mp hy i
  intro hp _ hv s hs
  exact (vanishing_iff s).mp hs ⟨_,hv⟩ hp

theorem analytic_closed (h : AnalyticSubset R A) : IsClosed A :=
  (support_vanishing h) ▸ (vanishing R A).closed

theorem all_analytic (R : LocRingSpC) : AnalyticSubset R Set.univ :=
  fun _ ↦ ⟨⊤,trivial,0,Fin.elim0,fun _ ↦ ⟨fun _ i ↦ i.elim0,fun _ ↦ trivial⟩⟩

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
