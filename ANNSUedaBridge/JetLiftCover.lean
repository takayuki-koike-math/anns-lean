module

public import ANNSUedaBridge.FormalLineCriterion
public import ANNSUeda.UedaAlong
public import ANNSUeda.UedaFrame

/-! # ANNS IV.8.3. Local nonvanishing lifts at one fixed order and descent on overlaps. -/

@[expose] public section
open Set Filter Function CategoryTheory
open scoped Topology Manifold ContDiff
open Ueda Ueda.Geometry Ueda.Formal TopologicalSpace
namespace ANNS.ChapterIV.SmoothCurve
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}

variable {J K : Type} {U : J → Set X} {Ω Ψ : Set X} {m n : ℕ}
namespace Line
variable {P : Line U}

/-- Nonzero lifts in local frames on an arbitrary refinement. -/
structure LiftCover (U : J → Set X) (C : Set X) (K : Type) where
  V : K → Set X
  isOpen : ∀ i, IsOpen (V i)
  covers : C ⊆ ⋃ i,V i
  ι : K → J
  sub : ∀ i,V i ⊆ U (ι i)
  a : K → X → ℂ
  hol : ∀ i, ContMDiffOn 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ (a i) (V i)
  ne : ∀ i x,x ∈ V i → a i x ≠ 0

def JetTrivial (P : Line U) (C : Set X) (n : ℕ) :=
  ∃ s : P.JetSection C n, s.Generates

namespace LiftCover
variable (L : LiftCover U C K)

def entry (i : K) (x : X) (hi : x ∈ L.V i) : Stalk x :=
  Main.scalarPointGerm _ (L.isOpen i) (L.a i) (L.hol i) x hi

theorem entry_unit (i : K) (x : X) (hi : x ∈ L.V i) : IsUnit (L.entry i x hi) :=
  (unitGerm _ (L.isOpen i) _ (L.hol i) (L.ne i) x hi).isUnit

def Glues (P : Line U) (n : ℕ) : Prop :=
  ∀ i j x (h : x ∈ C ∩ (L.V i ∩ L.V j)),
    L.entry i x h.2.1 - P.coefficient (L.ι i) (L.ι j) x
      ⟨L.sub i h.2.1,L.sub j h.2.2⟩ * L.entry j x h.2.2 ∈ ideal C x ^ (n+1)

def pick (x : C) : K := (mem_iUnion.mp (L.covers x.property)).choose

omit [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X] in
theorem picked (x : C) : x.val ∈ L.V (L.pick x) :=
  (mem_iUnion.mp (L.covers x.property)).choose_spec

def data (P : Line U) (n : ℕ) (i : J) (x : P.patches C i) :
    PointRing (E := ℂ × ℂ) C n x.val :=
  Ideal.Quotient.mk _ (P.coefficient i (L.ι (L.pick x.val)) _ ⟨x.property,L.sub _ (L.picked x.val)⟩ *
    L.entry _ _ (L.picked x.val))

theorem representation (h : L.Glues P n) (i : J) (x : P.patches C i)
    (k : K) (hk : (x.val : X) ∈ L.V k) :
    L.data P n i x = Ideal.Quotient.mk _
      (P.coefficient i (L.ι k) _ ⟨x.property,L.sub _ hk⟩ * L.entry k _ hk) := by
  have e := Ideal.Quotient.eq.mpr (h k (L.pick x.val) _ ⟨x.val.property,hk,L.picked x.val⟩)
  unfold data
  symm
  rw [map_mul,e,← map_mul,← mul_assoc,P.coefficient_law _ _ _ _
    ⟨⟨x.property,L.sub k hk⟩,L.sub _ (L.picked x.val)⟩]

end LiftCover
end Line

end
end ANNS.ChapterIV.SmoothCurve
