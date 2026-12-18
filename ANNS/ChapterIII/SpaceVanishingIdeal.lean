module

public import ANNS.ChapterIII.StalkConditions

/-! # ANNS III.2.37. The full vanishing ideal for arbitrary complex locally ringed spaces -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence

variable {A B : Set R.space} {D : Opens (H n)}

open IsLocalRing

def vanishing (R : LocRingSpC) (A : Set R.space) : DefiningIdeal R :=
  conditions (fun x ↦ if x ∈ A then maximalIdeal (LocalRing R x) else ⊤)

theorem vanishing_iff (s : Sections R.space U) :
    s ∈ (vanishing R A).onOpen U ↔ ∀ y : U, y.val ∈ A → R.value y s = 0 := by
  constructor
  · intro h y hy
    apply (R.value_eq_zero y s).mpr
    have hh := h y.val y.property
    simp only [ite_eq_left hy] at hh
    exact hh
  intro h y hy
  by_cases e : y ∈ A
  · simp only [ite_eq_left e]
    exact (R.value_eq_zero ⟨y,hy⟩ s).mp (h _ e)
  simp only [ite_eq_right e]
  exact Submodule.mem_top

theorem vanishing_germ (hx : x ∈ U) (s : Sections R.space U) :
    germAt R hx s ∈ (vanishing R A).atPoint x ↔
      ∀ᶠ y in 𝓝 x, ∀ h : y ∈ U, y ∈ A → R.value (U := U) ⟨y,h⟩ s = 0 := by
  change R.space.presheaf.germ U x hx s ∈ _ ↔ _
  rw [DefiningIdeal.germ_mem_iff]
  constructor
  · rintro ⟨V,i,hv,hs⟩
    filter_upwards [V.isOpen.mem_nhds hv] with y hy h ha
    exact (congrArg (R.germValue y) (R.space.presheaf.germ_res_apply i y hy s)).symm.trans
      ((vanishing_iff _).mp hs ⟨y,hy⟩ ha)
  intro h
  obtain ⟨W,hw,ho,hxW⟩ := mem_nhds_iff.mp h
  let V : Opens R.space := U ⊓ ⟨W,ho⟩
  let i : V ⟶ U := homOfLE inf_le_left
  refine ⟨V,i,⟨hx,hxW⟩,(vanishing_iff _).mpr (fun y ha ↦ ?_)⟩
  exact (congrArg (R.germValue y.val) (R.space.presheaf.germ_res_apply i y.val y.property s)).trans
    (hw y.property.2 y.property.1 ha)

theorem vanishing_radical (R : LocRingSpC) (A : Set R.space) (x : R.space) :
    ((vanishing R A).atPoint x).IsRadical := by
  rintro z ⟨n,hn⟩
  obtain ⟨V,hv,s,rfl⟩ := R.space.presheaf.exists_germ_eq z
  have h : germAt R hv (s ^ n) ∈ (vanishing R A).atPoint x := by rw [map_pow]; exact hn
  apply (vanishing_germ hv s).mpr
  filter_upwards [(vanishing_germ hv _).mp h] with y hy h ha
  exact eq_zero_of_pow_eq_zero ((map_pow (R.value (U := V) ⟨y,h⟩) s n).symm.trans (hy h ha))

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
