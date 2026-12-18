module

public import Oka.CoherentMaps
public import Oka.SupportEquations

/-! Local lifts and the support of a cokernel over a reduced space. -/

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

variable {M N : SheafOfModules.{0} A.R} (i : M ⟶ N)

theorem local_surjective :
    Function.Surjective (AtPoint.morph p i) ↔
      ∀ (U : Opens X) (_ : p ∈ U) (s : Sec N U),
        ∃ (D : Opens X) (j : D ≤ U), p ∈ D ∧ ∃ r : Sec M D,
          action i D r = rst N j s := by
  constructor
  · intro h U hp s
    obtain ⟨x,hx⟩ := h (AtPoint.germ N hp s)
    obtain ⟨D,_,hd,r,rfl⟩ := AtPoint.repr x hp
    rw [AtPoint.morph_germ] at hx
    obtain ⟨W,hw,j,k,e⟩ := AtPoint.common hx
    exact ⟨W,k,hw,rst M j r,(action_res i j r).trans e⟩
  intro t y
  obtain ⟨U,_,h,s,rfl⟩ := AtPoint.repr y (show p ∈ (⊤ : Opens X) from trivial)
  obtain ⟨D,j,hp,r,e⟩ := t U h s
  exact ⟨AtPoint.germ M hp r,by rw [AtPoint.morph_germ,e,AtPoint.at_res]⟩

theorem cokernel_off (h : N.IsFiniteType) :
    p ∉ moduleSupport (cokernel i) ↔ Function.Surjective (AtPoint.morph p i) := by
  constructor
  · intro e
    obtain ⟨V,hv,k⟩ := not_not.mp e
    apply (local_surjective i).mpr
    intro U hp s
    let W := U ⊓ V
    have j : W ≤ U := inf_le_left
    have l : W ≤ V := inf_le_right
    obtain ⟨D,r,hd,t,ht⟩ := coker_exact i (x := rst N j s)
      (k l _) p (show p ∈ W from ⟨hp,hv⟩)
    exact ⟨D,r.trans j,hd,t,ht.trans (rst_rst _ _ _ _)⟩
  intro e k
  have nt := (AtPoint.support_iff (finite_epi (cokernel.π i) inferInstance h)).mp k
  obtain ⟨z,hz⟩ := exists_ne (0 : AtPoint.G (cokernel i) p)
  obtain ⟨y,rfl⟩ := AtPoint.onto p (cokernel.π i) z
  obtain ⟨x,rfl⟩ := e y
  exact hz (AtPoint.zero_morph (cokernel.condition i) x)
end Oka.Grauert.Normalize
