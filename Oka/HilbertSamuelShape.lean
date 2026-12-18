module

public import Oka.HilbertSamuelAdic
public import Oka.HilbertSamuelTest

/-! Uniform bounds on the numbers of ideal and residue generators suffice for comparison of all orders. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.HilbertSamuel
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 240000
open Submodule
variable {d r n k : ℕ}
variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
variable {I : Ideal R} {x : Fin d → R} {w : Fin r → V}

theorem bounded_params (a : Submodule.FG I) (h : I.spanFinrank ≤ d) :
    ∃ x : Fin d → R, Ideal.span (range x) = I := by
  obtain ⟨s,b,e⟩ := a.exists_span_finset_card_eq_spanFinrank
  let u : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let g : Fin s.card → R := Subtype.val ∘ u
  let x : Fin d → R := fun i => if k : i.val < s.card then g ⟨i.val,k⟩ else 0
  refine ⟨x,le_antisymm (Ideal.span_le.mpr ?_) ?_⟩
  · rintro _ ⟨i,rfl⟩
    dsimp [x]
    split
    · rename_i l
      rw [← e]
      exact subset_span (show g ⟨i.val,l⟩ ∈ (s : Set R) from (u _).property)
    · exact I.zero_mem
  rw [← e]
  apply span_mono
  intro y hy
  obtain ⟨i,t⟩ := u.surjective ⟨y,hy⟩
  refine ⟨Fin.castLE (b.le.trans h) i,?_⟩
  have c : g i = y := congrArg Subtype.val t
  simpa only [x,Fin.val_castLE,dite_eq_left i.isLt] using c

variable [Module ℂ V]

omit [Module R V] in
theorem lift_residue (P : Submodule ℂ V) [FiniteDimensional ℂ (V ⧸ P)]
    (b : Module.finrank ℂ (V ⧸ P) ≤ r) :
    ∃ w : Fin r → V, span ℂ (range (P.mkQ ∘ w)) = ⊤ := by
  let B := Module.finBasis ℂ (V ⧸ P)
  choose y e using fun i => P.mkQ_surjective (B i)
  let w := Function.extend (Fin.castLE b) y (fun _ => 0)
  refine ⟨w,top_unique ?_⟩
  rw [← B.span_eq]
  apply span_mono
  rintro _ ⟨i,rfl⟩
  refine ⟨Fin.castLE b i,?_⟩
  rw [Function.comp_apply,show w _ = _ from (Fin.castLE_injective b).extend_apply y _ i,e]

variable [Module ℂ R] [IsScalarTower ℂ R V]

theorem shape (a : Submodule.FG I) (h : I.spanFinrank ≤ d)
    [FiniteDimensional ℂ (V ⧸ adic I V 1)] (b : Module.finrank ℂ (V ⧸ adic I V 1) ≤ r) :
    Realized d r (fun n => Module.finrank ℂ (V ⧸ adic I V (n+1))) := by
  obtain ⟨x,e⟩ := bounded_params a h
  obtain ⟨w,f⟩ := lift_residue (adic I V 1) b
  exact adic_realized e f
end Oka.Grauert.HilbertSamuel
