module

public import Oka.NormalizeHol

/-! Transfer holomorphic germs between a space and an open subspace, and glue total representatives. -/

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

open Stein.Open

theorem hol_onOpen {x : U} :
    Hol (onOpen A U) x (f ∘ Subtype.val) ↔ Hol A x.val f := by
  constructor
  · rintro ⟨V,hv,a,e⟩
    refine ⟨up U V,(up_mem U x).mpr hv,a,?_⟩
    rintro ⟨_,y,hy,rfl⟩
    exact e ⟨y,hy⟩
  rintro ⟨D,hd,a,e⟩
  refine ⟨down U D,hd,ρ A.R (Stein.Open.cut U D) a,fun y => ?_⟩
  change A.ev (⟨y.val.val,(up_mem U y.val).mpr y.property⟩ : up U (down U D)) _ = _
  rw [A.res,e]
  rfl

/-- Use any total representative of a section, taking zero off its domain. -/
def sectionFn (A : Functions X) (U : Opens X) (a : Coeff A.R U) (x : X) : ℂ :=
  if h : x ∈ U then A.ev ⟨x,h⟩ a else 0

theorem sectionFn_apply (a : Coeff A.R U) (h : x ∈ U) : sectionFn A U a x = A.ev ⟨x,h⟩ a :=
  dite_eq_left h

theorem sectionFn_hol (a : Coeff A.R U) (h : x ∈ U) : Hol A x (sectionFn A U a) :=
  ⟨U,h,a,fun y => (sectionFn_apply a y.property).symm⟩

theorem glue_subtype (f : U → ℂ)
    (h : ∀ x : U, ∃ g : X → ℂ, Hol A x.val g ∧ (g ∘ Subtype.val) =ᶠ[𝓝 x] f) :
    ∃ a : Coeff A.R U, ∀ x : U, A.ev x a = f x := by
  let w (x : X) := if hx : x ∈ U then f ⟨x,hx⟩ else 0
  have e (x : U) : w x = f x := dite_eq_left x.property
  have j (p : X) (hp : p ∈ U) : Hol A p w := by
    obtain ⟨g,hg,h'⟩ := h ⟨p,hp⟩
    apply (hol_onOpen (x := (⟨p,hp⟩ : U))).mp
    exact (hol_onOpen.mpr hg).congr (h'.trans (Filter.Eventually.of_forall fun x => (e x).symm))
  obtain ⟨a,t⟩ := glue j
  exact ⟨a,fun x => (t x).trans (e x)⟩
end Oka.Grauert.Normalize
