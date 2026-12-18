module

public import Oka.NormalizeOpen

/-! Arithmetic of holomorphic representatives. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {p x y : X} {U D : Opens X} {f g : X → ℂ}
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable [NormedAddCommGroup W] [NormedSpace ℂ W]
variable {Z : Set V} {T : Set W} {u : X → V} {v : V → X}
variable {I : Type} [Fintype I]

theorem hol_zero : Hol A p 0 := ⟨⊤,trivial,0,fun x => map_zero (A.ev x)⟩

theorem hol_one : Hol A p 1 := ⟨⊤,trivial,1,fun x => map_one (A.ev x)⟩

theorem hol_const (a : Atlas A) (z : ℂ) : Hol A p (fun _ => z) :=
  ⟨⊤,trivial,a.scalars z,a.ev_scalars z⟩

theorem Hol.neg (h : Hol A p f) : Hol A p (-f) := by
  obtain ⟨U,hp,a,t⟩ := h
  exact ⟨U,hp,-a,fun y => by rw [map_neg,t]; rfl⟩

theorem Hol.add (h : Hol A p f) (k : Hol A p g) : Hol A p (f + g) := by
  obtain ⟨U,hp,a,t⟩ := h
  obtain ⟨D,hq,b,r⟩ := k
  refine ⟨U ⊓ D,⟨hp,hq⟩,ρ A.R inf_le_left a + ρ A.R inf_le_right b,fun y => ?_⟩
  rw [map_add,A.res,A.res,t,r]
  rfl

theorem Hol.mul (h : Hol A p f) (k : Hol A p g) : Hol A p (f * g) := by
  obtain ⟨U,hp,a,t⟩ := h
  obtain ⟨D,hq,b,r⟩ := k
  refine ⟨U ⊓ D,⟨hp,hq⟩,ρ A.R inf_le_left a * ρ A.R inf_le_right b,fun y => ?_⟩
  rw [map_mul,A.res,A.res,t,r]
  rfl

theorem Hol.sub (h : Hol A p f) (k : Hol A p g) : Hol A p (f - g) := by
  obtain ⟨U,hp,a,t⟩ := h
  obtain ⟨D,hq,b,r⟩ := k
  refine ⟨U ⊓ D,⟨hp,hq⟩,ρ A.R inf_le_left a - ρ A.R inf_le_right b,fun y => ?_⟩
  rw [map_sub,A.res,A.res,t,r]
  rfl

theorem hol_sum {ι : Type} (s : Finset ι) (F : ι → X → ℂ)
    (h : ∀ i ∈ s, Hol A p (F i)) : Hol A p (fun y => ∑ i ∈ s, F i y) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact hol_zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
end Oka.Grauert.Normalize
