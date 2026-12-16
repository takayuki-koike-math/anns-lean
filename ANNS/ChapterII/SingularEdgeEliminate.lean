module

public import ANNS.ChapterII.SingularEdgeRefine

/-! # ANNS II.3.81. Finite elimination in the first quadrant with a different refinement at each step. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.TopologicalComparison.SingularEdge

universe u

open scoped Simplicial
open Integral.CechSimplicial Integral.FirstQuadrant
open Comparison
attribute [local instance] OrderedCech.has_ext
variable {X Y Z : TopCat.{u}} {ι κ τ : Type u}
    {U : ι → Opens X} {V : κ → Opens Y} {W : τ → Opens Z}
    {G F : Type u} [AddCommGroup G] [AddCommGroup F] {m n p q : ℕ}

open SmallSingular
open scoped Topology
open Integral.FirstQuadrant.Diagram
variable {U' : κ → Opens X} {U'' : τ → Opens X}

abbrev rho (r : Refinement U U') (G : Type u) [AddCommGroup G] := (refinement r).total G

theorem rho_id (x : AT U G) : (rho (.refl U) G).ambient x = x := rfl

theorem rho_comp (r : Refinement U U') (s : Refinement U' U'') (x : AT U G) :
    (rho (r.comp s) G).ambient x = (rho s G).ambient ((rho r G).ambient x) := rfl

theorem rho_axis (r : Refinement U U') (x : AT U G) (h : OnAxis x) :
    OnAxis ((rho r G).ambient x) := by
  intro p q
  change (rho r G).component p (q+1) (x p (q+1)) = 0
  rw [h p q,map_zero]

theorem rho_before (r : Refinement U U') (x : AT U G) (h : Before m x) :
    Before m ((rho r G).ambient x) := by
  intro p q hp
  change (rho r G).component p q (x p q) = 0
  rw [h p q hp,map_zero]

theorem lower_diagonal {t : AT U G} (ht : t ∈ (K U G).total.space ((m : ℤ)-1)) :
    (K U G).d t ∈ diagonal (Terms (patches U) G) m := by
  have h := (K U G).d_diagonal ht
  rw [sub_add_cancel] at h
  exact h

variable [T2Space X] [ParacompactSpace X] (h : LocallyContractibleSpace X)

include h in
theorem eliminate (hu : iSup U = ⊤) (x : AT U G)
    (hx : x ∈ (K U G).total.space m) (hd : OnAxis ((K U G).d x)) (k : ℕ) (hk : k ≤ m) :
    ∃ (κ : Type u) (V : κ → Opens X) (_ : iSup V = ⊤) (r : Refinement U V)
      (t : AT V G), t ∈ (K V G).total.space ((m : ℤ)-1) ∧
        Before k ((rho r G).ambient x - (K V G).d t) := by
  induction k with
  | zero => exact ⟨ι,U,hu,.refl U,0,Submodule.zero_mem _,fun _ _ h ↦ False.elim (by omega)⟩
  | succ k ih =>
    obtain ⟨κ,V,hv,r,t,ht,hb⟩ := ih (by omega)
    let y := (rho r G).ambient x - (K V G).d t
    have hy : y ∈ (K V G).total.space m :=
      Submodule.sub_mem _ ((rho r G).ambient_total _ _ hx) (lower_diagonal ht)
    have hdy : OnAxis ((K V G).d y) := by
      unfold y
      rw [map_sub,(K V G).d_square,sub_zero,(rho r G).ambient_d]
      exact rho_axis r _ hd
    let q := m-k-1
    have hkq : k+q+1=m := by dsimp [q]; omega
    obtain ⟨W,hw,s,b,he⟩ := refined_primitive h hv (y k (q+1))
      ((K V G).vertical_closed_at hb hdy (q+1))
    let u := single (Terms (patches W) G) k q b
    refine ⟨X,W,hw,r.comp s,(rho s G).ambient t + u,?_,?_⟩
    · apply Submodule.add_mem _ ((rho s G).ambient_total _ _ ht)
      have H := single_diagonal (Terms (patches W) G) k q b
      rw [show (k : ℤ)+q=(m : ℤ)-1 by omega] at H
      exact H
    · rw [rho_comp,map_add,(rho s G).ambient_d,← sub_sub,← map_sub]
      exact (K W G).eliminate_step hkq ((rho s G).ambient_total _ _ hy) (rho_before s y hb) b he

include h in
theorem normalize (hu : iSup U = ⊤) (x : AT U G)
    (hx : x ∈ (K U G).total.space m) (hd : OnAxis ((K U G).d x)) :
    ∃ (κ : Type u) (V : κ → Opens X) (_ : iSup V = ⊤) (r : Refinement U V)
      (t : AT V G), t ∈ (K V G).total.space ((m : ℤ)-1) ∧
        OnAxis ((rho r G).ambient x - (K V G).d t) := by
  obtain ⟨κ,V,hv,r,t,ht,hb⟩ := eliminate h hu x hx hd m le_rfl
  refine ⟨κ,V,hv,r,t,ht,?_⟩
  have hy := ((K V G).total.space m).sub_mem ((rho r G).ambient_total _ _ hx) (lower_diagonal ht)
  intro p q
  by_cases hp : p < m
  · exact hb p (q+1) hp
  · exact hy p (q+1) (by omega)

end ANNS.ChapterII.OrderedCech.TopologicalComparison.SingularEdge
