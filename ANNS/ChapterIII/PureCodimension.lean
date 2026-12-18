module

public import ANNS.ChapterIII.CodimensionSupport
public import ANNS.ChapterIII.PureByBranches

/-! # ANNS III.2.51. Uniform codimension in an equidimensional manifold -/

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

namespace Codimension

open Dimension
open scoped ENat

theorem of_pure (h : IsComplexSpace R) (hn : PureDim R n) (J : DefiningIdeal R)
    (hj : LocallyFinitelyGenerated J.asModule) (hd : Pure J.object m) :
    PureCodim R J.support (n - m) := by
  intro x hx
  exact atPoint_closed h J hj ⟨x,hx⟩ (smooth (hn x)) (hd.2 _)

theorem pure_iff (h : IsComplexSpace R) (hn : PureDim R n) (J : DefiningIdeal R)
    (hj : LocallyFinitelyGenerated J.asModule) (hc : IsComplexSpace J.object)
    (hne : Nonempty J.base) :
    PureCodim R J.support k ↔ k ≤ n ∧ Pure J.object (n - k) := by
  constructor
  · intro hcod
    have arith (p : J.base) : ∃ d : ℕ, localDim J.object p = d ∧ k + d = n := by
      obtain ⟨d,hd⟩ := local_finite hc p
      have e := closed_add h J hj p (smooth (hn p.val)) hd
      rw [hcod p.val p.property] at e
      exact ⟨d,hd,e⟩
    refine ⟨?_,hne,fun p ↦ ?_⟩
    · obtain ⟨p⟩ := hne
      obtain ⟨d,_,e⟩ := arith p
      omega
    obtain ⟨d,hd,e⟩ := arith p
    exact hd.trans (congrArg Nat.cast (by omega : d = n - k))
  rintro ⟨hle,hp⟩
  simpa only [Nat.sub_sub_self hle] using of_pure h hn J hj hp

theorem pure_iff_branches (h : IsComplexSpace R) (hn : PureDim R n)
    (ha : AnalyticSubset R A) (he : A.Nonempty) :
    PureCodim R A k ↔ k ≤ n ∧
      ∀ p : (vanishing R A).base, ∀ P : SetGerm (vanishing R A).object p,
      Branches.Component (vanishing R A).object p ⊤ P →
      ofGerm (vanishing R A).object p P = ((n - k : ℕ) : Value) := by
  obtain ⟨x,hx⟩ := he
  have hc := (Reduction.canonical h ha).2.1
  have hne : Nonempty (vanishing R A).base := ⟨⟨x,(support_vanishing ha).ge hx⟩⟩
  have e := pure_iff (k := k) h hn _ (theorem_2_163 h ha).1 hc hne
  rwa [support_vanishing ha,pure_iff_components hc hne] at e

end Codimension

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
