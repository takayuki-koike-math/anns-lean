module

public import ANNS.ChapterIII.ClosedBranchTransfer
public import ANNS.ChapterIII.PrimeDimension

/-! # ANNS III.2.60. Every local branch of a pure codimension set has that codimension -/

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

namespace Branches

open AnalyticGeometry.Codimension Dimension
open scoped ENat

variable {P Q Z : SetGerm R x}

theorem trace_component (K : DefiningIdeal R) (p : K.base)
    (h : IsComplexSpace R) (hk : IsComplexSpace K.object)
    (hf : LocallyFinitelyGenerated K.asModule)
    (ha : Component R p.val (setGerm R p.val K.support) (setGerm R p.val A)) :
    Component K.object p ⊤ (setGerm K.object p (K.j ⁻¹' A)) := by
  refine ⟨trace_irreducible K p A h hk ha.2.1 ha.1,le_top,?_⟩
  intro Z hz _ he
  obtain ⟨E,rfl⟩ := representative Z
  have hh := closed_irreducible K p E h hk hf hz
  have ho := (closed_le K).mpr he
  rw [closed_trace K p A ha.2.1] at ho
  have hs : setGerm R p.val (K.j '' E) ≤ setGerm R p.val K.support :=
    set_le.mpr (Eventually.of_forall fun _ ⟨y,_,e⟩ ↦ e ▸ y.property)
  rw [← closed_le K,closed_trace K p A ha.2.1]
  exact ha.2.2 _ hh hs ho

theorem realized_in_support (K : DefiningIdeal R) (p : K.base)
    (h : IsComplexSpace R) (hk : IsComplexSpace K.object)
    (hf : LocallyFinitelyGenerated K.asModule) {P : SetGerm R p.val}
    (ha : Component R p.val (setGerm R p.val K.support) P)
    {N : Set R.space} (hn : N ∈ 𝓝 p.val) :
    ∃ q : K.base, q.val ∈ N ∧ localDim K.object q = ofGerm R p.val P := by
  obtain ⟨E,rfl⟩ := representative P
  have hh := trace_component K p h hk hf ha
  obtain ⟨q,hq,_,he,_⟩ := branch_realized hk hh
    (show K.j ⁻¹' N ∈ 𝓝 p from K.inclusion_closed.continuous.continuousAt hn)
  exact ⟨q,hq,he.trans (trace_dimension K p E ha.2.1)⟩

theorem component_dim (h : IsComplexSpace R) (hd : Weil.ConstantDim R)
    (ha : AnalyticSubset R A) (hc : PureCodim R A n)
    (hx : x ∈ A) (hp : Component R x (setGerm R x A) P) :
    ofGerm R x P + n = localDim R x := by
  let K := vanishing R A
  let p : K.base := ⟨x,(support_vanishing ha).ge hx⟩
  have hf := (theorem_2_163 h ha).1
  have eq : Component R x (setGerm R x K.support) P := (support_vanishing ha).symm ▸ hp
  obtain ⟨q,hq,he⟩ := realized_in_support K p h (Reduction.canonical h ha).2.1 hf eq
    (show {y | localDim R y = localDim R x} ∈ 𝓝 x from IsLocallyConstant.eventually_eq hd x)
  have hK : PureCodim R K.support n := (support_vanishing ha).symm ▸ hc
  have ht := closed_formula h K hf q
  rw [hK _ q.property,he,add_comm] at ht
  exact ht.trans hq

end Branches

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
