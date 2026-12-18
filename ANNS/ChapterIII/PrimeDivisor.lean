module

public import ANNS.ChapterIII.PureCodimension
public import ANNS.ChapterIII.IrreducibleClosedSpace
public import ANNS.ChapterIII.AnalyticFiniteUnion

/-! # ANNS III.2.59. Irreducible hypersurfaces, including the pure-dimensional convention on spaces -/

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

namespace Weil

open AnalyticGeometry.Codimension Dimension
open scoped ENat

/-- Prime divisors on either a manifold or a pure-dimensional complex space. -/
def IsPrimeDivisor (R : LocRingSpC) (A : Set R.space) : Prop :=
  AnalyticSubset R A ∧ Components.Irreducible R A ∧ PureCodim R A 1

abbrev Component (R : LocRingSpC) := {A : Set R.space // IsPrimeDivisor R A}

theorem on_manifold (h : IsComplexManifold R) :
    IsPrimeDivisor R A ↔ Hypersurface R A ∧ Components.Irreducible R A :=
  ⟨fun ⟨ha,hi,hc⟩ ↦ ⟨⟨h,ha,hc⟩,hi⟩,fun ⟨⟨_,ha,hc⟩,hi⟩ ↦ ⟨ha,hi,hc⟩⟩

theorem on_pure_space (h : IsComplexSpace R) (hn : Pure R n)
    (ha : AnalyticSubset R A) (hi : Components.Irreducible R A) :
    IsPrimeDivisor R A ↔ 0 < n ∧ dim (vanishing R A).object = ((n-1 : ℕ) : Value) := by
  obtain ⟨m,hm⟩ := hi.pure h ha
  have step (p : (vanishing R A).base) : atPoint R A p.val + m = n := by
    have e := closed_add h _ (theorem_2_163 h ha).1 p (hn.2 p.val) (hm.2 p)
    exact (congrArg (fun S ↦ atPoint R S p.val + m) (support_vanishing ha).symm).trans e
  rw [hm.dim_eq]
  obtain ⟨p⟩ := hm.1
  constructor
  · rintro ⟨_,_,hc⟩
    have eq := step p
    rw [hc _ ((support_vanishing ha).le p.property)] at eq
    exact ⟨by omega,congrArg Nat.cast (by omega : m = n - 1)⟩
  · rintro ⟨hn',he⟩
    have he' : m = n - 1 := by exact_mod_cast he
    refine ⟨ha,hi,fun y hy ↦ ?_⟩
    have eq : atPoint R A y + m = n := step ⟨y,(support_vanishing ha).ge hy⟩
    omega

theorem Component.closed (P : Component R) : IsClosed P.val := analytic_closed P.property.1

theorem Component.nonempty (P : Component R) : P.val.Nonempty := P.property.2.1.1

end Weil

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
