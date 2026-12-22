module

public import Oka.SteinFactorCharts

/-! # ANNS IV.2.14–16. Transport of functions and the Stein condition over a homeomorphism -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option Elab.async false

open Filter Topology TopologicalSpace
open Oka.Stein Oka.Grauert Oka.AnalyticSheaf Oka.Transfer

namespace ValueTransport
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y} {U : Opens X} {V : Opens Y}

/-- Pullback at the level of the functions of a reduced ringed space. -/
def Pull (A : Functions X) (B : Functions Y) (j : X → Y) : Prop :=
  ∀ ⦃U : Opens X⦄ ⦃V : Opens Y⦄, MapsTo j U V → ∀ b : Coeff B.R V,
    ∃ a : Coeff A.R U, ∀ x : U, ∀ hx : j x ∈ V, A.ev x a = B.ev ⟨j x,hx⟩ b

variable {e : X ≃ₜ Y}

theorem chart (p : Pull A B e) (q : Pull B A e.symm) : Chart A B e where
  emb := e.isOpenEmbedding
  pull := fun {S T} i b => p (U := S) (V := T) i b
  forward := by
    intro S a
    let T : Opens Y := ⟨e '' S,e.isOpenMap _ S.isOpen⟩
    have h : MapsTo e.symm T S := by
      rintro _ ⟨x,hx,rfl⟩
      rwa [e.symm_apply_apply]
    obtain ⟨b,g⟩ := q h a
    refine ⟨T,b,rfl,fun x hx => ?_⟩
    have t := g ⟨e x,hx⟩ (h hx)
    have y : (⟨e.symm (e x),h hx⟩ : S) = x := Subtype.ext (e.symm_apply_apply x)
    exact (congrArg (fun z : S => A.ev z a) y.symm).trans t.symm

theorem stein [T2Space X] (p : Pull A B e) (q : Pull B A e.symm) (b : IsStein B) :
    IsStein A := SteinFactor.stein_homeo (chart p q) b

/-- Restriction of the pullback condition to arbitrary corresponding opens. -/
theorem Pull.on {j : X → Y} (p : Pull A B j) (r : U → V)
    (d : ∀ x, (r x).val = j x.val) : Pull (onOpen A U) (onOpen B V) r := by
  intro S T m b
  have i : MapsTo j (Open.up U S) (Open.up V T) := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨r x,m hx,d x⟩
  obtain ⟨a,t⟩ := p i b
  refine ⟨a,fun x hx => ?_⟩
  have u := (Open.up_mem U x.val).mpr x.property
  refine (t ⟨x.val.val,u⟩ (i u)).trans ?_
  exact congrArg (fun y : Open.up V T => B.ev y b) (Subtype.ext (d x.val).symm)

def between (e : X ≃ₜ Y) (h : ∀ x, x ∈ U ↔ e x ∈ V) : U ≃ₜ V where
  toFun x := ⟨e x,(h x).mp x.property⟩
  invFun y := ⟨e.symm y,(h _).mpr (by rw [e.apply_symm_apply]; exact y.property)⟩
  left_inv x := Subtype.ext (e.symm_apply_apply _)
  right_inv y := Subtype.ext (e.apply_symm_apply _)
  continuous_toFun := (e.continuous.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (e.symm.continuous.comp continuous_subtypeVal).subtype_mk _

theorem stein_open [T2Space X] (p : Pull A B e) (q : Pull B A e.symm)
    (h : ∀ x, x ∈ U ↔ e x ∈ V) (b : SteinOpen B V) : SteinOpen A U :=
  stein (e := between e h) (p.on _ fun _ => rfl) (q.on _ fun _ => rfl) b

end ValueTransport

end ANNS.ChapterIV.SteinLimit
