module

public import ANNS.ChapterIII.PshClosedWindow
public import ANNS.ChapterIII.StrictTests

/-! # ANNS III.2.87. Equivalent germ and closed-window formulations for arbitrary local extension conditions. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.Space

open ANNS.OneVariable Real Metric MeasureTheory Filter Set
open scoped Topology ContDiff Classical

open ComplexTangent TopologicalSpace CategoryTheory
open Oka.Stein Oka.Grauert Oka.Transfer

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {A : Functions X} {B : Functions Y} {C : Functions Z} {x : X} {y : Y}
    {n m k : ℕ} {D : Type} {u : X → D} {U V : Opens X} {f : TopCat.of X ⟶ TopCat.of Y}

abbrev Condition (D : Type) := ∀ n : ℕ, Set (H n) → (H n → D) → Prop

def Restricts (P : Condition D) : Prop :=
  ∀ {n : ℕ} {S T : Set (H n)} {g : H n → D},T ⊆ S → P n S g → P n T g

def InPatch (a : Patch A x) (P : Condition D) (u : X → D) : Prop :=
  ∃ (S : Set (H a.dim)) (g : H a.dim → D),IsOpen S ∧ a.j x ∈ S ∧
    P a.dim S g ∧ u =ᶠ[𝓝 x] g ∘ a.j

def Extends (A : Functions X) (P : Condition D) (u : X → D) (x : X) : Prop :=
  ∃ a : Patch A x,InPatch a P u

def ClosedExtension (A : Functions X) (P : Condition D) (u : X → D) (x : X) : Prop :=
  ∃ (a : Patch A x) (S : Set (H a.dim)) (g : H a.dim → D),IsOpen S ∧
    a.ClosedIn S ∧ P a.dim S g ∧ EqOn u (g ∘ a.j) a.base

variable {P Q : Condition D}

theorem closed_iff (hP : Restricts P) :
    Extends A P u x ↔ ClosedExtension A P u x := by
  constructor
  · rintro ⟨a,S,g,ho,hx,hg,he⟩
    obtain ⟨Ω,hΩ,_,hs,W,i,hm,hc,he'⟩ := a.window he (ho.mem_nhds hx)
    exact ⟨a.cut i hm,Ω,g,hΩ,hc,hP hs hg,fun _ hy ↦ he' _ hy⟩
  rintro ⟨a,S,g,ho,hc,hg,he⟩
  exact ⟨a,S,g,ho,hc.1 a.center,hg,he.eventuallyEq_of_mem (a.base.isOpen.mem_nhds a.mem)⟩

theorem Extends.mono (h : Extends A P u x)
    (hpq : ∀ n S g, P n S g → Q n S g) : Extends A Q u x := by
  obtain ⟨a,S,g,ho,hx,hg,he⟩ := h
  exact ⟨a,S,g,ho,hx,hpq _ _ _ hg,he⟩

theorem Extends.map {E : Type} (h : Extends A P u x) {Q : Condition E} (φ : D → E)
    (hpq : ∀ n S g,P n S g → Q n S (φ ∘ g)) : Extends A Q (φ ∘ u) x := by
  obtain ⟨a,S,g,ho,hx,hg,he⟩ := h
  exact ⟨a,S,φ ∘ g,ho,hx,hpq _ _ _ hg,he.fun_comp φ⟩

theorem Extends.congr {v : X → D} (h : Extends A P u x) (e : u =ᶠ[𝓝 x] v) :
    Extends A P v x := by
  obtain ⟨a,S,g,ho,hx,hg,he⟩ := h
  exact ⟨a,S,g,ho,hx,hg,e.symm.trans he⟩

theorem Extends.near (h : Extends A P u x) :
    ∀ᶠ y in 𝓝 x,Extends A P u y := by
  obtain ⟨a,S,g,ho,hx,hg,he⟩ := h
  filter_upwards [a.base.isOpen.mem_nhds a.mem,a.continuousAt.eventually (ho.eventually_mem hx),
    he.eventuallyEq_nhds] with y hy hy' he'
  exact ⟨⟨a.base,hy,a.dim,a.j,a.pres⟩,S,g,ho,hy',hg,he'⟩

end ANNS.ChapterIII.Plurisubharmonic.Space
