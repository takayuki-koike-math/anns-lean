module

public import Oka.UniformStationary

/-! The adjunction between submodules of global sections and sheaf submodules, given by local linear combinations and evaluation at the top open. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Saturation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {M N : SheafOfModules.{0} S} {E F Z : Set Y} {p y : Y} {U V W : Opens Y}
variable (P Q : Submodule (Coeff S ⊤) (Sec M ⊤)) (K L : M.Submodule)

abbrev values : Submodule (Coeff S ⊤) (Sec M ⊤) := K.obj (op ⊤)

abbrev family : P → Sec M ⊤ := Subtype.val

abbrev associated : M.Submodule := Uniformity.hull (family P)

theorem unit : P ≤ values (associated P) := by
  intro x hx
  have e : rst M (le_top (a := (⊤ : Opens Y))) x = x := rst_id _ _
  rw [← e]
  exact SiteSections.span_mem M (Thickening.asSection ∘ family P)
    (X := op ⊤) (Submodule.subset_span ⟨⟨x,hx⟩,rfl⟩)

theorem adjoint : associated P ≤ K ↔ P ≤ values K := by
  constructor
  · intro h
    exact (unit P).trans (h (op ⊤))
  intro h U
  apply Uniformity.minimal (family P) K _ U.unop
  intro V t
  exact K.map (homOfLE (le_top (a := V))).op (h t.property)

theorem gc : GaloisConnection
    (associated (M := M)) (values (M := M)) := fun _ _ => adjoint _ _

theorem counit : associated (values K) ≤ K := (adjoint _ _).mpr le_rfl

def saturate := values (associated P)

theorem monotone : Monotone (saturate (M := M)) := gc.monotone_u.comp gc.monotone_l

theorem retract : associated (saturate P) = associated P :=
  le_antisymm (counit _) (gc.monotone_l (unit P))

theorem idempotent : saturate (saturate P) = saturate P :=
  congrArg values (retract P)

def Saturated : Prop := saturate P = P

theorem saturated_values : Saturated (values K) :=
  le_antisymm (gc.monotone_u (counit K)) (unit _)

theorem saturated : Saturated (saturate P) := idempotent P
end Oka.Grauert.Saturation
