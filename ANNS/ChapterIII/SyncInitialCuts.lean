module

public import ANNS.ChapterIII.SyncCompareRemainders

/-! # ANNS III.2.71–72. All initial segments of the common linear order -/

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
variable {R S T L P Q U V N O X Y G J : LocRingSpC} {n m k l d e : ℕ}
variable {π : T ⟶ R} {ρ : L ⟶ S} {φ : U ⟶ P} {ψ : V ⟶ Q}
variable {τ : N ⟶ T} {θ : O ⟶ L} {ξ : X ⟶ U} {η : Y ⟶ V}
variable {Z K : Set R.space} {W E : Set S.space} {F : Set P.space} {H : Set Q.space}
variable {r : Route π k} {s : Route ρ l} {t : Route φ d} {u : Route ψ m}
variable {a : Pairs R S} {b : Pairs P Q}
variable {A M C : FiniteIdeal R} {B H₁ D : FiniteIdeal S}
    {A₁ : FiniteIdeal T} {B₁ : FiniteIdeal L} {P₀ M₀ : FiniteIdeal P} {Q₀ N₀ : FiniteIdeal Q}
    {i : G ⟶ R} {j : G ⟶ S} {f : G ⟶ P} {g : G ⟶ Q}
    {i₁ : G ⟶ T} {j₁ : G ⟶ L} {f₁ : G ⟶ U} {g₁ : G ⟶ V}
    {i₂ : J ⟶ R} {j₂ : J ⟶ S} {f₂ : J ⟶ P} {g₂ : J ⟶ Q}
    {q : G ⟶ J} {j₃ : R ⟶ P} {j₄ : R ⟶ Q} {r₃ : T ⟶ U} {r₄ : T ⟶ V}
    {h : IsComplexManifold R} {h₁ : IsComplexManifold S} {x₀ : R.space}
variable {Γ : Comparisons R} {Δ : Comparisons S}
open LocalBlowups MinimalAmbient CompactPart
attribute [local instance] SharedOpen.lOpen SharedOpen.rOpen
variable {w : SharedOpen R S} {z : SharedOpen P Q}
    {r₁ : Route τ d} {s₁ : Route θ e} {t₁ : Route ξ k} {u₁ : Route η l}
variable {xs ys : List (ℚ × Event R)} {a₀ b₀ : Event R} {d₀ : ℚ}
    {D₀ : CompactExhaustion R.space} {atlas : ResolutionAtlas π}
variable {as₀ bs₀ cs₀ : List (Event R)}
variable {u v w₀ : Vertex R}
variable {σ : L ⟶ R} {ψ₀ : S ⟶ R} {q₀ : J ⟶ G}
variable {A₀ B₀ C₀ : LowerSet ℚ}

namespace Labels

variable {α β : Type*} {x : List (ℚ × α)} {y : List (ℚ × β)} {s : α → β → Prop}

def early (C : LowerSet ℚ) (x : List (ℚ × α)) :=
  x.filter fun t => decide (t.1 ∈ C)

def late (C : LowerSet ℚ) (x : List (ℚ × α)) :=
  x.filter fun t => decide (t.1 ∉ C)

def during (B C : LowerSet ℚ) (x : List (ℚ × α)) := early C (late B x)

theorem partition (d : Ordered x) (C : LowerSet ℚ) : early C x ++ late C x = x := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    obtain ⟨g,f⟩ := List.pairwise_cons.mp d
    by_cases e : a.1 ∈ C
    · simp only [early,late,List.filter_cons,e,decide_true,ite_true,not_true_eq_false,
        decide_false,Bool.false_eq_true,ite_false,List.cons_append]
      exact congrArg (List.cons a) (ih f)
    have b (t : ℚ × α) (h : t ∈ a::x) : t.1 ∉ C := by
      rcases List.mem_cons.mp h with rfl|h
      · exact e
      · exact fun u => e (C.lower (g t h).le u)
    have u : early C (a::x) = [] :=
      List.filter_eq_nil_iff.mpr fun t h l => b t h (of_decide_eq_true l)
    have v : late C (a::x) = a::x :=
      List.filter_eq_self.mpr fun t h => decide_eq_true (b t h)
    rw [u,v,List.nil_append]

theorem cut_twice (h : B₀ ≤ C₀) (x : List (ℚ × α)) :
    late C₀ (late B₀ x) = late C₀ x := by
  rw [late,late,List.filter_filter,late]
  congr 1
  funext t
  by_cases e : t.1 ∈ C₀
  · simp [e]
  · have l : t.1 ∉ B₀ := fun g => e (h g)
    simp [l]

theorem sections (d : Ordered x) (h : B₀ ≤ C₀) :
    during B₀ C₀ x ++ late C₀ x = late B₀ x := by
  have w : Ordered (late B₀ x) := List.Pairwise.filter _ d
  exact (cut_twice h x) ▸ partition w C₀

theorem during_mem {t : ℚ} {b : α} : (t,b) ∈ during B₀ C₀ x ↔
    (t,b) ∈ x ∧ t ∉ B₀ ∧ t ∈ C₀ := by
  simp [during,early,late,and_comm]

theorem late_top (x : List (ℚ × α)) : late ⊤ x = [] :=
  List.filter_eq_nil_iff.mpr (fun _ _ h => of_decide_eq_true h LowerSet.mem_top)

theorem early_bot (x : List (ℚ × α)) : early ⊥ x = [] :=
  List.filter_eq_nil_iff.mpr (fun _ _ h => LowerSet.notMem_bot (of_decide_eq_true h))

theorem compare_late (d : List.Forall₂ (Aligned s) x y) (C : LowerSet ℚ) :
    List.Forall₂ s ((late C x).map Prod.snd) ((late C y).map Prod.snd) := by
  induction d with
  | nil => exact .nil
  | cons h _ ih =>
    unfold late at *
    rw [List.filter_cons,List.filter_cons,h.1]
    split
    · exact .cons h.2 ih
    · exact ih

end Labels

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
