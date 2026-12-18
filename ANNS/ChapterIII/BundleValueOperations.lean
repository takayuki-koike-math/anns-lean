module

public import ANNS.ChapterIII.BundleRead

/-! # ANNS III.2.58. The section sheaf agrees with the pointwise definition, including restrictions and scalars -/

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

namespace SpaceBundle

open RankDescent Descent Descent.Frame Bundle Matrix
open scoped CousinData.Vector Bundle

variable {X : LocRingSpC} {D E : Opens X.space} {r : ℕ}

namespace Object
variable {P Q : Object X r} {ι : Type}

variable (P : Object X r)

def values (h : IsComplexSpace X) (hr : Reduced X) (D : Opens X.space) :
    sec P.sections D ≃ P.Sec D :=
  Equiv.ofBijective (fun s ↦ ⟨P.evaluate s,P.regular s⟩) (by
    constructor
    · intro s t e
      exact P.injective h hr D (congrArg Subtype.val e)
    · rintro ⟨s,hs⟩
      obtain ⟨u,hu⟩ := (P.holomorphic_iff h hr).mp hs
      exact ⟨u,Subtype.ext hu⟩)

theorem evaluate_res (l : E ≤ D) (s : P.A.tuples D) (x : E) :
    P.evaluate (P.A.restrict l s) x = P.evaluate s ⟨x.val,l x.property⟩ := by
  obtain ⟨i,hi⟩ := P.charts.cover x.val
  apply (P.frame i x.val ((P.mem i).mp hi)).injective
  let y : ↥(E ⊓ P.A.U i) := ⟨x.val,x.property,(P.mem i).mp hi⟩
  exact (P.read _ x i _).trans ((vector_res (X := X) (inf_le_inf l le_rfl) y (s.val i)).trans
    (P.read s ⟨x.val,l x.property⟩ i _).symm)

theorem values_res (h : IsComplexSpace X) (hr : Reduced X)
    (l : E ≤ D) (s : sec P.sections D) (x : E) :
    (P.values h hr E (resM l s)).val x = (P.values h hr D s).val ⟨x.val,l x.property⟩ :=
  P.evaluate_res l s x

theorem evaluate_add (s t : P.A.tuples D) (x : D) :
    P.evaluate (s + t) x = P.evaluate s x + P.evaluate t x := by
  obtain ⟨i,hi⟩ := P.charts.cover x.val
  apply (P.frame i x.val ((P.mem i).mp hi)).injective
  rw [map_add,P.read,P.read,P.read]
  let y : ↥(D ⊓ P.A.U i) := ⟨x.val,x.property,(P.mem i).mp hi⟩
  exact funext fun j ↦ map_add (X.value y) (s.val i j) (t.val i j)

theorem evaluate_smul (a : Sections X.space D) (s : P.A.tuples D) (x : D) :
    P.evaluate (a • s) x = X.value x a • P.evaluate s x := by
  obtain ⟨i,hi⟩ := P.charts.cover x.val
  apply (P.frame i x.val ((P.mem i).mp hi)).injective
  rw [map_smul,P.read,P.read]
  let y : ↥(D ⊓ P.A.U i) := ⟨x.val,x.property,(P.mem i).mp hi⟩
  funext j
  exact (map_mul (X.value y) (resR (X := X.space.toRingedSpace) inf_le_left a)
    (s.val i j)).trans (congrArg (· * X.value y (s.val i j)) (value_res (R := X) inf_le_left a y))

end Object

end SpaceBundle

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
