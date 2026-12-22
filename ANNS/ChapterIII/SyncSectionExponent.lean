module

public import ANNS.ChapterIII.SyncThroughExponent

/-! # ANNS III.2.71–72. The least power on every subopen is governed precisely by the axes it meets -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1260000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
open ANNS.ChapterIII.Coherence OpenRestriction PointPrincipal Crossings
open StrictBlowup RegularCenter Along Monomial Reduction
attribute [local instance] OpenLift.incl_open IdentityGluing.Square.immersion


open LocalBlowups
variable {R S T G J L M N P Q : LocRingSpC} {Z K : Set R.space}
    {π : T ⟶ R} {σ : S ⟶ R} {i : G ⟶ R} {q : J ⟶ G} {p : N ⟶ J} {r : M ⟶ N}
    {a : OrderedBlowups π Z} {U : Opens R.space} {t : ℚ} {l : List ℚ}
    {B C E : LowerSet ℚ}
open ANNS.ChapterII.SheafModules LocalCoordinates Principal Fractions Twist
open ANNS.ChapterIII.ComplexTangent
open QuotientCoherence (germAt germAt_res)
open scoped nonZeroDivisors
variable {A : DefiningIdeal R} {x : R.space} {n : ℕ} {D : Opens (H n)}

namespace ReducedExceptional

variable {V W : Opens (model D).space} {J : DefiningIdeal (model D)}
    {p : D} {s : Finset (Fin n)} {d : Fin n → ℕ}

def meeting (p : D) (s : Finset (Fin n)) (W : Opens (model D).space) : Finset (Fin n) :=
  s.filter fun i => ∃ q : D, q ∈ W ∧ q.val i = p.val i

theorem meeting_bound (p : D) (s : Finset (Fin n)) (W : Opens (model D).space)
    (d : Fin n → ℕ) (m : ℕ) :
    (meeting p s W).sup d ≤ m ↔ ∀ q : W, (through p q.val s).sup d ≤ m := by
  simp only [meeting,Finset.sup_le_iff,Finset.mem_filter,through_iff]
  constructor
  · exact fun h q i hi => h i ⟨hi.1,q.val,q.property,hi.2⟩
  rintro h i ⟨hi,q,w,e⟩
  exact h ⟨q,w⟩ i ⟨hi,e⟩

theorem section_bound (pos : ∀ i ∈ s, 0 < d i) (g : Generates J (powers p s d V))
    (h : W ≤ V) (m : ℕ) :
    (radical J).onOpen W ^ m ≤ J.onOpen W ↔ (meeting p s W).sup d ≤ m := by
  rw [once_on_open pos g h,Ideal.span_singleton_pow,Ideal.span_singleton_le_iff_mem,
    J.onOpen_iff,meeting_bound]
  apply forall_congr'
  intro q
  change (QuotientCoherence.germAt (model D) q.property) ((once p s W) ^ m) ∈
    J.atPoint q.val ↔ _
  rw [map_pow,germ_once,g ⟨q.val,h q.property⟩,germ_powers]
  exact exponent_iff _ _ _ _ _

theorem section_bound_at_center (pos : ∀ i ∈ s, 0 < d i)
    (g : Generates J (powers p s d V)) (h : W ≤ V) (w : p ∈ W) (m : ℕ) :
    (J.onOpen W).radical ^ m ≤ J.onOpen W ↔ s.sup d ≤ m := by
  have e : meeting p s W = s := by
    ext i
    rw [meeting,Finset.mem_filter]
    exact ⟨And.left,fun b => ⟨b,p,w,rfl⟩⟩
  rw [← sections_radical pos g h,section_bound pos g h,e]

end ReducedExceptional

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
