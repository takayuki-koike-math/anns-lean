module

public import Oka.ModuleSupport
public import Oka.ModuleStalk
public import Oka.LocalAnalyticSets

/-! Detect finite type support by nonzero stalks and nonzero germs of any choice of local generators. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AtPoint
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf
variable {X : Type} [TopologicalSpace X] {A : Functions X} {M : SheafOfModules.{0} A.R}
variable {E F : Set X} {p : X} {U V W : Opens X} {I : Type}
open Thickening



/-- Nonvanishing of the germ, not of the pointwise value of a section. -/
def germSupport (M : SheafOfModules.{0} A.R) (s : Sec M U) :=
  {x : X | ∃ hx : x ∈ U, germ M hx s ≠ 0}

theorem germSupport_le (s : Sec M U) : germSupport M s ⊆ moduleSupport M := by
  rintro x ⟨hx,h⟩ ⟨V,hv,hz⟩
  have he := at_res (M := M) (inf_le_left : U ⊓ V ≤ U) ⟨hx,hv⟩ s
  exact h (he.symm.trans (by rw [hz inf_le_right (rst M (inf_le_left : U ⊓ V ≤ U) s),at_zero]))

theorem support_generated [Fintype I] {g : I → Sec M U}
    (h : Generates M g) (hp : p ∈ U) :
    p ∈ moduleSupport M ↔ p ∈ ⋃ i, germSupport M (g i) := by
  rw [mem_iUnion]
  constructor
  · intro hs
    by_contra hn
    have he (i : I) : germ M hp (g i) = 0 :=
      Classical.byContradiction fun h => hn ⟨i,hp,h⟩
    choose V hv k e using fun i => vanishes (he i)
    obtain ⟨W,j,hw,l⟩ := refine_all hp hv
    have hz (i : I) : rst M j (g i) = 0 :=
      (rst_rst M (l i) (k i) (g i)).symm.trans (by rw [e,rst_zero])
    apply hs
    refine ⟨W,hw,?_⟩
    intro T r s
    choose D m hd b hb using fun x : T => h.expand (r.trans j) s x x.property
    apply local_eq _ m (fun x hx => ⟨⟨x,hx⟩,hd ⟨x,hx⟩⟩)
    intro x
    rw [rst_zero,← hb]
    apply Finset.sum_eq_zero
    intro i _
    rw [← rst_rst M ((m x).trans r) j,hz,rst_zero,smul_zero]
  · rintro ⟨i,hi⟩
    exact germSupport_le _ hi

theorem support_iff (h : M.IsFiniteType) :
    p ∈ moduleSupport M ↔ Nontrivial (G M p) := by
  constructor
  · intro hp
    obtain ⟨U,hu,I,fi,g,hg⟩ := generating h p
    obtain ⟨i,hi⟩ := mem_iUnion.mp ((support_generated hg hu).mp hp)
    obtain ⟨hx,he⟩ := hi
    exact ⟨germ M hx (g i),0,he⟩
  · intro hn
    obtain ⟨x,hx⟩ := exists_ne (0 : G M p)
    obtain ⟨V,_,hv,s,rfl⟩ := repr x (show p ∈ (⊤ : Opens X) from trivial)
    exact germSupport_le s ⟨hv,hx⟩

end Oka.Grauert.AtPoint
