module

public import ANNS.ChapterIII.HolomorphicJacobian

/-! # ANNS III.1, pp.371–372. Biholomorphic equivalence of open sets -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 550000

namespace ANNS.ChapterIII

open Set Filter ComplexTangent Jacobian
open scoped Topology Classical ContDiff Matrix

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
  {U : Set E} {V : Set F} {W : Set G} {f : E → F} {g : F → E} {p : E}

/-- Representatives can be chosen freely outside the two indicated open sets. -/
structure Biholomorphic (f : E → F) (g : F → E) (U : Set E) (V : Set F) : Prop where
  source : IsOpen U
  target : IsOpen V
  forward : AnalyticOnNhd ℂ f U
  backward : AnalyticOnNhd ℂ g V
  map : MapsTo f U V
  invMap : MapsTo g V U
  left : LeftInvOn g f U
  right : RightInvOn g f V

namespace Biholomorphic

theorem symm (h : Biholomorphic f g U V) : Biholomorphic g f V U :=
  ⟨h.target,h.source,h.backward,h.forward,h.invMap,h.map,h.right,h.left⟩

def homeo (h : Biholomorphic f g U V) : OpenPartialHomeomorph E F where
  toFun := f
  invFun := g
  source := U
  target := V
  map_source' := h.map
  map_target' := h.invMap
  left_inv' _ hx := h.left hx
  right_inv' _ hx := h.right hx
  open_source := h.source
  open_target := h.target
  continuousOn_toFun := h.forward.continuousOn
  continuousOn_invFun := h.backward.continuousOn

theorem bijOn (h : Biholomorphic f g U V) : BijOn f U V :=
  h.homeo.bijOn

theorem refl (ho : IsOpen U) : Biholomorphic id id U U :=
  ⟨ho,ho,fun _ _ ↦ analyticAt_id,fun _ _ ↦ analyticAt_id,mapsTo_id _,mapsTo_id _,
    fun _ _ ↦ rfl,fun _ _ ↦ rfl⟩

theorem trans {r : F → G} {s : G → F} (h : Biholomorphic f g U V)
    (k : Biholomorphic r s V W) : Biholomorphic (r ∘ f) (g ∘ s) U W := by
  refine ⟨h.source,k.target,fun x hx ↦ (k.forward _ (h.map hx)).comp (h.forward x hx),
    fun x hx ↦ (h.backward _ (k.invMap hx)).comp (k.backward x hx),
    k.map.comp h.map,h.invMap.comp k.invMap,?_,?_⟩
  · intro x hx
    simp only [Function.comp_apply,k.left (h.map hx),h.left hx]
  · intro x hx
    simp only [Function.comp_apply,h.right (k.invMap hx),k.right hx]

theorem analytic_comp_iff (h : Biholomorphic f g U V) {r : F → G} :
    AnalyticOnNhd ℂ (r ∘ f) U ↔ AnalyticOnNhd ℂ r V := by
  constructor
  · intro hr x hx
    have hh := (hr _ (h.invMap hx)).comp (h.backward x hx)
    apply hh.congr
    filter_upwards [h.target.mem_nhds hx] with y hy
    simp only [Function.comp_apply,h.right hy]
  · exact fun hr x hx ↦ (hr _ (h.map hx)).comp (h.forward x hx)

end Biholomorphic
end ANNS.ChapterIII
