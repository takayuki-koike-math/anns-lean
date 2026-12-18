module

public import Oka.ProperBaseStalk

/-! Sections of the inverse image on a compact fibre as a stalk, including empty fibres. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ProperBase
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y} {f : TopCat.of X ⟶ TopCat.of Y}
variable (σ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
  (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)
variable (c : ℂ →+* Coeff S ⊤) (p : Y)
variable (M : SheafOfModules.{0} R) {N : SheafOfModules.{0} R}
variable [T2Space X] (h : ProperAt f p)

include h

omit [T2Space X] in
theorem toSections_injective : Function.Injective (toSections σ c p M) := by
  rw [injective_iff_map_eq_zero]
  intro w e
  obtain ⟨U,_,hu,s,rfl⟩ := repr w (show p ∈ (⊤ : Opens Y) from trivial)
  rw [toSections_germ] at e
  obtain ⟨D,hD,j,r⟩ := CompactTrace.sections_zero (F := under M) (contained p f hu)
    (upstairs σ M U s) e
  obtain ⟨V,hv,t⟩ := h.small D hD
  have i : V ⊓ U ≤ U := inf_le_right
  have k : pre f (V ⊓ U) ≤ D := (pre_le f inf_le_left).trans t
  have a : rst (push σ M) i s = 0 := by
    apply (upstairs σ M (V ⊓ U)).injective
    rw [map_zero,up_rst]
    have e' := congrArg (Cartan.rr (under M) k) r
    rw [Cartan.rr_rr,map_zero] at e'
    exact e'
  rw [← at_res c i (show p ∈ V ⊓ U from ⟨hv,hu⟩) s,a,at_zero]

theorem toSections_surjective : Function.Surjective (toSections σ c p M) := by
  intro x
  obtain ⟨D,hD,t,e⟩ := CompactTrace.sections_onto (F := under M) h.compact x
  obtain ⟨U,hu,j⟩ := h.small D hD
  let s : Sec M (pre f U) := Cartan.rr (under M) j t
  refine ⟨germ c _ hu ((upstairs σ M U).symm s),?_⟩
  rw [toSections_germ]
  exact (CompactTrace.restrictTop_res (F := under M) (contained p f hu) hD j t).trans e

def stalk : G c (push σ M) p ≃+ sections f p M :=
  AddEquiv.ofBijective (toSections σ c p M)
    ⟨toSections_injective σ c p M h,toSections_surjective σ c p M h⟩

theorem stalk_germ (hu : p ∈ U) (s : Sec (push σ M) U) :
    stalk σ c p M h (germ c _ hu s) = restrict σ p M hu s :=
  toSections_germ σ c p M hu s
end Oka.Grauert.ProperBase
