module

public import Oka.BlockPresentations

/-! A finite signed formula for each entry of the recursive ordered Čech
differential. The same faces work for every shrinking. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Blocks
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Cech Montel
open Compact (Inside scalar ev_scalar)
open scoped Pointwise
variable {X I : Type} [TopologicalSpace X] {A : Functions X} {l : List I}
variable {M : SheafOfModules.{0} A.R}
variable {Ω Λ Γ Δ : I → Opens X} {n q : ℕ}
variable (sm : Smooth A)
variable {P Q : Layout l}
variable {Ξ Ψ : I → Opens X}
open Form


structure Faces (M : SheafOfModules.{0} A.R) (t : Pick l (n+1)) where
  J : Type
  finite : Fintype J
  face : J → Pick l n
  sign : J → ℤ
  le : ∀ (Ω : I → Opens X) (U : Opens X) j, area Ω U t ≤ area Ω U (face j)
  formula : ∀ (Ω : I → Opens X) (U : Opens X) (x : Co M Ω U l n),
    δ x t = ∑ j, sign j • rst M (le Ω U j) (x (face j))

namespace Faces
variable (M)
instance idx {t : Pick l (n+1)} (s : Faces M t) : Fintype s.J := s.finite

theorem exists_faces (t : Pick l (n+1)) : Nonempty (Faces M t) := by
  induction l generalizing n with
  | nil => cases t
  | cons a l ih =>
    cases t with
    | skip t =>
      obtain ⟨s⟩ := ih t
      cases n with
      | zero =>
        have e (j : s.J) : s.face j = .nil := by cases s.face j; rfl
        refine ⟨⟨s.J,s.finite,fun _ => .nil,s.sign,fun Ω U _ => area_le _,?_⟩⟩
        intro Ω U x
        have h := s.formula Ω U (aug Ω l (x .nil))
        change δ (aug Ω l (x .nil)) t = _
        refine h.trans (Finset.sum_congr rfl ?_)
        intro j _
        generalize s.le Ω U j = w
        revert w
        rw [e j]
        intro w
        rfl
      | succ n =>
        exact ⟨⟨s.J,s.finite,fun j => .skip (s.face j),s.sign,s.le,
          fun Ω U x => s.formula Ω U (fst x)⟩⟩
    | take t =>
      cases n with
      | zero =>
        cases t
        refine ⟨⟨Unit,inferInstance,fun _ => .nil,fun _ => 1,fun _ _ _ => inf_le_left,?_⟩⟩
        intro Ω U x
        rw [Fintype.sum_unique,one_smul]
        rfl
      | succ n =>
        obtain ⟨s⟩ := ih t
        let u : Unit ⊕ s.J → Pick (a::l) (n+1) := Sum.elim (fun _ => .skip t)
          (fun j => .take (s.face j))
        let c : Unit ⊕ s.J → ℤ := Sum.elim (fun _ => 1) (fun j => -s.sign j)
        have sub (Ω : I → Opens X) (U : Opens X) (j) :
            area Ω U (Pick.take (a := a) t) ≤ area Ω U (u j) := by
          cases j with
          | inl => exact mono le_rfl inf_le_left t
          | inr j => exact s.le Ω (U ⊓ Ω a) j
        refine ⟨⟨_,inferInstance,u,c,sub,?_⟩⟩
        intro Ω U x
        change rst M (mono le_rfl (inf_le_left (b := Ω a)) t) (fst x t) -
          δ (snd x) t = _
        rw [Fintype.sum_sum_type,Fintype.sum_unique,s.formula,sub_eq_add_neg,← Finset.sum_neg_distrib]
        apply congrArg₂ (· + ·)
        · exact (one_smul ℤ _).symm
        · apply Finset.sum_congr rfl
          intro j _
          exact (neg_smul (s.sign j) _).symm

end Faces

end Oka.Grauert.Blocks
