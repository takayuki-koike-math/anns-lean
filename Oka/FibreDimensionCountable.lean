module

public import Oka.FibreDimensionSteinJump
public import Oka.AnalyticDimensionMaximalAt

/-! A scalar cut lowers the local dimension everywhere outside countably many parameter values. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.FibreDimension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 620000
open Transfer Stein AnalyticSheaf AnalyticSpace StalkRing RegularSequence AnalyticDimension AnalyticSets
open scoped ENat
variable {X Y Z : AnalyticSpace} {I J : Type} [Fintype I] [Fintype J]
variable {W : AnalyticSpace} {x : X} {y : Y} {z : Z} {w : W}
variable {k n d m : ℕ} {P Q : ClosedIdeal X} {f : X ⟶ Y}
variable {E F L : Set X} {D : Set Y} {q : ℕ}

def constantValues (E : Set X) (g : X → ℂ) : Set ℂ :=
  ⋃ F ∈ components X.A E, {t | ∀ z ∈ F, g z = t}

theorem constantValues_countable (a : AnalyticSubset X.A E) (g : X → ℂ) :
    (constantValues E g).Countable := by
  apply (AnalyticSets.countable X.atlas a).biUnion
  intro F h
  apply Set.Subsingleton.countable
  obtain ⟨p,hp⟩ := h.1.2.1.1
  exact fun _ s _ t => (s p hp).symm.trans (t p hp)

theorem cut_drop (a : AnalyticSubset X.A E) {g : X → ℂ} {t : ℂ}
    (d : AnalyticSubset X.A {z | g z = t}) (u : t ∉ constantValues E g)
    (hx : x ∈ E ∩ {z | g z = t}) :
    localDim X.A (E ∩ {z | g z = t}) x + 1 ≤ localDim X.A E x := by
  obtain ⟨L,c,_,w⟩ := component_max X.atlas (AnalyticSets.inter a d) hx
  obtain ⟨G,b,j⟩ := bigger X.atlas a (show L ∈ parts X.A E from
    ⟨c.1.1,c.1.2.1,c.1.2.2.trans inter_subset_left⟩)
  have ne : ¬ G ⊆ L := by
    intro v
    exact u (mem_iUnion₂.mpr ⟨G,b,fun _ p => (c.1.2.2 (v p)).2⟩)
  rw [← w]
  exact (AnalyticDimension.drop X.atlas b.1.1 b.1.2.1 c.1.1 ⟨j,ne⟩ x).trans
    (localDim_mono X.A (Eventually.of_forall fun _ z => b.1.2.2 z))

def Below (E : Set X) (n : ℕ) : Prop := ∀ x ∈ E, localDim X.A E x < n

theorem Below.cut (b : Below E (n+1)) (a : AnalyticSubset X.A E) {g : X → ℂ} {t : ℂ}
    (d : AnalyticSubset X.A {z | g z = t}) (u : t ∉ constantValues E g) :
    Below (E ∩ {z | g z = t}) n := by
  intro x hx
  have e := (cut_drop a d u hx).trans_lt (b x hx.1)
  obtain ⟨k,l⟩ := localDim_finite X.atlas hx
  rw [l,← Nat.cast_succ,Nat.cast_lt] at e
  rw [l,Nat.cast_lt]
  exact Nat.lt_of_succ_lt_succ e
end Oka.Grauert.AnalyticSpace.FibreDimension
