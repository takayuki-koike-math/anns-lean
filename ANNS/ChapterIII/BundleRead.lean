module

public import ANNS.ChapterIII.BundleFrameValues

/-! # ANNS III.2.58. Pointwise sections and compatible families of holomorphic coefficients -/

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

/-- Coefficients are holomorphic in every chart. -/
def Holomorphic (D : Opens X.space) (s : ∀ x : D, P.V x.val) : Prop :=
  ∀ i : P.A.I, ∃ v : Coeff X r (D ⊓ P.A.U i),
    ∀ x : ↥(D ⊓ P.A.U i), P.frame i x.val x.property.2 (s ⟨x.val,x.property.1⟩) = vector X x v

abbrev Sec (D : Opens X.space) := {s : ∀ x : D, P.V x.val // P.Holomorphic D s}

def evaluate (s : P.A.tuples D) (x : D) : P.V x.val :=
  let i := (P.charts.cover x.val).choose
  let hi := (P.mem i).mp (P.charts.cover x.val).choose_spec
  (P.frame i x.val hi).symm
    (vector X (D := D ⊓ P.A.U i) ⟨x.val,x.property,hi⟩ (s.val i))

theorem read (s : P.A.tuples D) (x : D) (i : P.A.I) (hi : x.val ∈ P.A.U i) :
    P.frame i x.val hi (P.evaluate s x) =
      vector X (D := D ⊓ P.A.U i) ⟨x.val,x.property,hi⟩ (s.val i) := by
  let j := (P.charts.cover x.val).choose
  let hj := (P.mem j).mp (P.charts.cover x.val).choose_spec
  let T : Opens X.space := D ⊓ P.A.U i ⊓ P.A.U j
  let y : T := ⟨x.val,⟨x.property,hi⟩,hj⟩
  have e := congrArg (vector X y) (s.property i j T
    (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right) inf_le_right)
  rw [act_value,vector_res,vector_res,eval_g] at e
  exact (P.transition i j x.val hi hj _).trans e.symm

theorem regular (s : P.A.tuples D) : P.Holomorphic D (P.evaluate s) :=
  fun i ↦ ⟨s.val i,fun x ↦ P.read s ⟨x.val,x.property.1⟩ i x.property.2⟩

theorem injective (h : IsComplexSpace X) (hr : Reduced X) (D : Opens X.space) :
    Function.Injective (P.evaluate (D := D)) := by
  intro s t e
  apply Subtype.ext
  funext i
  apply vector_ext h hr
  intro x
  let y : D := ⟨x.val,x.property.1⟩
  exact (P.read s y i x.property.2).symm.trans
    ((congrArg (P.frame i y.val x.property.2) (congrFun e y)).trans (P.read t y i x.property.2))

theorem holomorphic_iff (h : IsComplexSpace X) (hr : Reduced X) {s : ∀ x : D, P.V x.val} :
    P.Holomorphic D s ↔ ∃ u : P.A.tuples D, P.evaluate u = s := by
  constructor
  · intro hs
    choose v hv using hs
    have hv' : v ∈ P.A.tuples D := by
      intro i j T a b c
      apply vector_ext h hr
      intro x
      rw [act_value,vector_res,vector_res,eval_g,← hv,← hv]
      exact P.frame_change i j x.val (b x.property) (c x.property) _
    refine ⟨⟨v,hv'⟩,?_⟩
    funext x
    obtain ⟨i,hi⟩ := P.charts.cover x.val
    have he := (P.mem i).mp hi
    apply (P.frame i x.val he).injective
    rw [P.read]
    exact (hv i ⟨x.val,x.property,he⟩).symm
  · rintro ⟨u,rfl⟩
    exact P.regular u

end Object

end SpaceBundle

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
