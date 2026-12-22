module

public import ANNSUeda.Order

/-! # ANNS IV.8.13. The first obstruction to increasing the order. -/

@[expose] public section
open Set Filter Function CategoryTheory
open scoped Topology Manifold ContDiff
open Ueda Ueda.Geometry
namespace ANNS.ChapterIV.SmoothCurve
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}

variable {J K L : Type} {Ω Ψ Θ : Set X} {m n : ℕ}
  {A : System C J Ω} {B : System C K Ψ} {D : System C L Θ}

theorem System.Matches.refl (A : System C J Ω) : A.Matches A id :=
  ⟨fun _ => Subset.rfl,fun i x h => by simp,fun _ _ _ _ => rfl⟩

theorem System.Matches.trans {ι : K → J} {κ : L → K}
    (h : A.Matches B ι) (g : B.Matches D κ) : A.Matches D (ι ∘ κ) := by
  refine ⟨fun i => (g.sub i).trans (h.sub _),?_,?_⟩
  · intro i x hx
    have u := (ideal C x ^ 2).add_mem (g.first i x hx) (h.first (κ i) x ⟨hx.1,g.sub i hx.2⟩)
    rwa [sub_add_sub_cancel] at u
  · intro i j x hx
    exact (g.transition i j x hx).trans
      (h.transition _ _ x ⟨g.sub i hx.1,g.sub j hx.2⟩)

theorem System.Order.attains (h : A.Order m) : A.Attains m :=
  ⟨J,Ω,A,id,Matches.refl A,h⟩

theorem System.Attains.exists_order (h : A.Attains m) : HasOrder C m := by
  obtain ⟨K,Ψ,B,_,_,ho⟩ := h
  exact ⟨K,Ψ,B,ho⟩

theorem System.Infinite.infiniteType (h : A.Infinite) : InfiniteType C :=
  fun m => (h m).exists_order

theorem HasOrder.mono (h : HasOrder C m) (hn : n ≤ m) : HasOrder C n := by
  obtain ⟨J,Ω,A,ho⟩ := h
  exact ⟨J,Ω,A,ho.mono hn⟩

theorem FiniteType.first (h : FiniteType C m) :
    ∀ n, HasOrder C n ↔ n ≤ m := by
  intro n
  exact ⟨fun e => le_of_not_gt fun l => h.2.2 (e.mono l),h.2.1.mono⟩

theorem FiniteType.unique (h : FiniteType C m) (k : FiniteType C n) : m = n :=
  le_antisymm ((k.first _).mp h.2.1) ((h.first _).mp k.2.1)

theorem FiniteType.not_infinite (h : FiniteType C m) : ¬ InfiniteType C :=
  fun e => h.2.2 (e m)

theorem finite_iff (h : HasOrder C 1) :
    (∃ m, FiniteType C m) ↔ ¬ InfiniteType C := by
  classical
  constructor
  · rintro ⟨_,hm⟩
    exact hm.not_infinite
  intro he
  have w : ∃ m, ¬ HasOrder C (m+1) := not_forall.mp he
  let m := Nat.find w
  have hfail : ¬ HasOrder C (m+1) := Nat.find_spec w
  have hm : 0 < m := Nat.pos_of_ne_zero fun h0 => hfail (h0.symm ▸ h)
  refine ⟨m,hm,?_,hfail⟩
  have hw := not_not.mp (Nat.find_min w (show m-1 < Nat.find w by change m-1 < m;omega))
  rwa [Nat.sub_add_cancel hm] at hw

end
end ANNS.ChapterIV.SmoothCurve
