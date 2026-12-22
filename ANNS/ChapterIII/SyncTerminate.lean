module

public import ANNS.ChapterIII.SyncPeel

/-! # ANNS III.2.71–72. Termination for the true incidence families on the successive spaces -/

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
variable {R S T L G N Q P : LocRingSpC} {n m k d l : ℕ} {ι σ : Type}
variable {π : T ⟶ R} {ρ : L ⟶ S} {τ : N ⟶ T} {θ : Q ⟶ L}
variable {i : G ⟶ R} {j : G ⟶ S} {f : G ⟶ T} {g : G ⟶ L} {q : P ⟶ G}
variable {Z K U : Set R.space} {W E V : Set S.space} {X : Set T.space} {Y : Set L.space}
variable {A M : FiniteIdeal R} {B H₁ : FiniteIdeal S} {C : FiniteIdeal T} {D : FiniteIdeal L}
variable {r : Route π k} {s : Route ρ l} {t : Route τ d} {u : Route θ m}
variable {F : ι → Set R.space} {H : ι → Set S.space}
variable {a : Pairs R S}
variable {α : List (Set R.space)} {β : List (Set S.space)}
    {γ : List (Set T.space)} {δ : List (Set L.space)}
variable {Γ : Comparisons R} {Δ : Comparisons S}
    {h : IsComplexManifold R} {y : IsComplexManifold S}
open Threshold
variable {w : List ι} {z : List σ} {I J : Finset ι} {I₁ J₁ : Finset σ}
    {e : ι → ℕ} {b : σ → ℕ} {μ : Faces ι} {ν : Faces σ}
    {p N₀ : ℕ} {B₀ : σ → Set S.space}

theorem canPeel_bounded (hm : 0 < m) (N₀ p : ℕ) :
    ∀ {R : LocRingSpC} {ι : Type} [Finite ι] {F : ι → Set R.space}
      {e : ι → ℕ} (w : List ι), Boundary F →
      (∀ i, e i ≤ N₀) → Bounded (faces F) e m N₀ p → CanPeel m F e w := by
  induction p with
  | zero =>
    intro R ι _ F e w _ v g
    exact ⟨R,𝟙 R,0,idle R,
      .done (below_iff.mpr (fun I c => (c.priority_pos hm).not_ge (g _ c)))⟩
  | succ p ih =>
    suffices ∀ q : ℕ, ∀ {R : LocRingSpC} {ι : Type} [Finite ι] {F : ι → Set R.space}
        {e : ι → ℕ} (w : List ι), Boundary F →
        (∀ i, e i ≤ N₀) → Bounded (faces F) e m N₀ (p+1) →
        (topFaces (faces F) e m N₀ (p+1)).ncard = q → CanPeel m F e w by
      intro R ι _ F e w h v g
      exact this _ w h v g rfl
    intro q
    induction q using Nat.strong_induction_on with
    | ind q hq =>
      intro R ι _ F e w h v g t
      by_cases a : Bounded (faces F) e m N₀ p
      · exact ih w h v a
      unfold Threshold.Bounded at a
      push Not at a
      obtain ⟨J,b,r⟩ := a
      obtain ⟨I,c,f⟩ := exists_best_top hm w v g ⟨J,b,r⟩
      obtain ⟨T,π,s,u,z⟩ := h.next (c.ok.nonempty hm)
      rw [← after_stratum] at u z
      have y := g.drop v c.ok f z
      rw [t] at y
      obtain ⟨L,ρ,l,r,x⟩ := hq _ y (none :: w.map some) u
        (g.weights v hm c.ok f) (g.after v c.ok f z) rfl
      exact ⟨L,ρ ≫ π,1+l,_,.step c s x⟩

theorem canPeel [Finite ι] (hm : 0 < m) (h : Boundary F) (e : ι → ℕ) (w : List ι) :
    CanPeel m F e w := by
  let _ := Fintype.ofFinite ι
  let _ : Finite (Finset ι) :=
    Finite.of_injective (fun C : Finset ι => (C : Set ι)) Finset.coe_injective
  let _ := Fintype.ofFinite (Finset ι)
  let N₀ := ∑ i, e i
  let p := ∑ I : Finset ι, priority N₀ m e I
  apply canPeel_bounded hm N₀ p w h
  · exact fun i => Finset.single_le_sum (f := e) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  exact fun I _ => Finset.single_le_sum (f := priority N₀ m e)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ I)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
