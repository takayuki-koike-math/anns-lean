module

public import Oka.AdicCohomologicalDimension
public import Oka.AbGlue

/-! Any module sheaf with a closed discrete support is flasque. In particular a finite support contributes no higher cohomology. -/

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



theorem flasque_supported (M : SheafOfModules.{0} R)
    (h : ∀ K ⊆ moduleSupport M, IsClosed K) : TopCat.Sheaf.IsFlasque (under M) where
  epi {_ _} i := by
    apply (AddCommGrpCat.epi_iff_surjective _).mpr
    suffices e : ∀ {U V : Opens X} (j : V ≤ U) (s : Sec M V), ∃ t, rst M j t = s from e i.unop.le
    intro U V j s
    let W : Opens X := ⟨(moduleSupport M ∩ (V : Set X))ᶜ,
      (h _ inter_subset_left).isOpen_compl⟩
    have ho : V ⊓ W ≤ offSupport M := fun _ hx hm => hx.2 ⟨hm,hx.1⟩
    have he : rr (under M) (inf_le_left (a := V) (b := W)) s =
        rr (under M) inf_le_right 0 := by
      change rst M (inf_le_left (a := V) (b := W)) s = rst M inf_le_right 0
      rw [rst_zero]
      exact zero_off M ho _
    obtain ⟨b,hb,_⟩ := glue_two (under M) s 0 he
    have k : U ≤ V ⊔ W := by
      intro x _
      by_cases hx : x ∈ V
      · exact Or.inl hx
      · exact Or.inr fun a => hx a.2
    exact ⟨rst M k b,(rst_rst M j k b).trans hb⟩

theorem finite_support [T1Space X] (M : SheafOfModules.{0} R) (h : (moduleSupport M).Finite) (q : ℕ) :
    Subsingleton ((under M).H (q+1)) :=
  flasque_acyclic q (flasque_supported M (fun _ i => (h.subset i).isClosed))

variable [T2Space X] [T1Space Y] (a : Atlas A) (c : ℂ →+* Coeff S ⊤)
variable (l : List (Coeff S ⊤)) (hp : Only D l p)

include a hp in
theorem finite_levels (h : (moduleSupport M ∩ Fiber f p).Finite) (q n : ℕ) :
    Subsingleton (onLevel u M (q+1) c p l n) := by
  let H := Q u M (mixed l n)
  have hs := overPoint u M p l a hp n
  have he := finite_support H (h.subset (fun x hx => ⟨support T M _ hx,hs x hx⟩)) q
  let _ := Serre.complexModule ((pull u.σ ⊤).comp c) H (q+1)
  let _ := OnFibre.scalarModule f p ((pull u.σ ⊤).comp c) H (q+1)
  let e := OnFibre.excision hs ((pull u.σ ⊤).comp c) (q+1)
  exact ⟨fun x y => e.symm.injective (he.elim _ _)⟩
end Oka.Grauert.Adic
