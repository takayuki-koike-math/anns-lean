module

public import Oka.AdicCompletionModel

/-! The quotient by a pulled-back ideal represents the universal annihilation condition. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Adic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Horseshoe
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y} {V W U : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g)
variable {M N : SheafOfModules.{0} R} {L : SheafOfModules.{0} S}
open Cartan Parameter ComplexStalk

variable {l m r : List (Coeff S ⊤)}


theorem times_add (z w : Coeff R ⊤) : times T M (z+w) = times T M z + times T M w := by
  ext U x
  change ρ R (le_top (a := U.unop)) (z+w) • x =
    ρ R (le_top (a := U.unop)) z • x + ρ R (le_top (a := U.unop)) w • x
  rw [map_add,add_smul]

theorem times_zero : times T M 0 = 0 := by
  ext U x
  change ρ R (le_top (a := U.unop)) 0 • x = 0
  rw [map_zero,zero_smul]

theorem ideal_kills (M : SheafOfModules.{0} R) {z : Coeff S ⊤} (hz : z ∈ ideal l) :
    times T M (pull u.σ ⊤ z) ≫ out u M l = 0 := by
  induction hz using Submodule.span_induction with
  | mem x hx => exact π_kills T M (List.mem_map_of_mem (f := pull u.σ ⊤) hx)
  | zero => rw [map_zero,times_zero,zero_comp]
  | add x y _ _ hx hy => rw [map_add,times_add,Preadditive.add_comp,hx,hy,add_zero]
  | smul a x _ hx =>
    rw [smul_eq_mul,map_mul,times_mul,Category.assoc,hx,comp_zero]

theorem universal (a : M ⟶ N) :
    (∀ z ∈ ideal l, times T M (pull u.σ ⊤ z) ≫ a = 0) ↔
    ∃! b : Q u M l ⟶ N, out u M l ≫ b = a := by
  constructor
  · intro h
    have e : ∀ s ∈ l.map (pull u.σ ⊤), times T M s ≫ a = 0 := by
      intro s hs
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hs
      exact h z (Ideal.subset_span hz)
    obtain ⟨b,hb⟩ := lift T M a e
    exact ⟨b,hb,fun b' hb' => (cancel_epi (out u M l)).mp (hb'.trans hb.symm)⟩
  · rintro ⟨b,rfl,_⟩ z hz
    rw [← Category.assoc,ideal_kills u M hz,zero_comp]
end Oka.Grauert.Adic
