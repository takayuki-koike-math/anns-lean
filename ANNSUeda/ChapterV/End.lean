module

public import ANNSUeda.Type

/-! # ANNS V.4.1. The punctured neighborhood filter along the entire center. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace ANNS.ChapterV
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 185000
set_option maxRecDepth 4096
variable {X : Type} [TopologicalSpace X] {Z : Set X}
  {u v ψ φ r s : X → ℝ} {a b c : ℝ}


/-- Evaluate functions only off the center, with a common neighborhood for
each estimate. Values on the center and outside a chosen model are immaterial. -/
def punctured (Z : Set X) : Filter X := 𝓝ˢ Z ⊓ 𝓟 Zᶜ

theorem eventually_punctured {P : X → Prop} :
    (∀ᶠ x in punctured Z,P x) ↔
      ∃ U : Set X,IsOpen U ∧ Z ⊆ U ∧ ∀ x ∈ U \ Z,P x := by
  rw [punctured,eventually_inf_principal]
  constructor
  · intro h
    obtain ⟨U,ho,hs,hp⟩ := mem_nhdsSet_iff_exists.mp h
    exact ⟨U,ho,hs,fun x hx => hp hx.1 hx.2⟩
  rintro ⟨U,ho,hs,hp⟩
  exact mem_nhdsSet_iff_exists.mpr ⟨U,ho,hs,fun x hx hn => hp x ⟨hx,hn⟩⟩

theorem eventually_punctured_iff {P : X → Prop} :
    (∀ᶠ x in punctured Z,P x) ↔ ∀ p ∈ Z,∀ᶠ x in 𝓝[Zᶜ] p,P x := by
  simp only [punctured,nhdsWithin,eventually_inf_principal,eventually_nhdsSet_iff_forall]

theorem punctured_le : punctured Z ≤ 𝓝ˢ Z := inf_le_left

theorem off_center : ∀ᶠ x in punctured Z,x ∉ Z :=
  eventually_punctured.mpr ⟨univ,isOpen_univ,subset_univ _,fun _ h => h.2⟩

theorem mem_punctured {U : Set X} (h : U ∈ 𝓝ˢ Z) :
    ∀ᶠ x in punctured Z,x ∈ U \ Z :=
  (show ∀ᶠ x in punctured Z,x ∈ U from punctured_le h).and off_center

theorem punctured_neBot_iff :
    (punctured Z).NeBot ↔ ∀ U : Set X,IsOpen U → Z ⊆ U → (U \ Z).Nonempty := by
  constructor
  · intro h U ho hs
    exact (mem_punctured (ho.mem_nhdsSet.mpr hs)).exists
  intro h
  rw [Filter.neBot_iff]
  intro he
  obtain ⟨U,ho,hs,hp⟩ := eventually_punctured.mp
    (show ∀ᶠ _ in punctured Z,False by simp [he])
  obtain ⟨x,hx⟩ := h U ho hs
  exact hp x hx

theorem punctured_neBot (h : Z.Nonempty) (hi : interior Z = ∅) : (punctured Z).NeBot := by
  apply punctured_neBot_iff.mpr
  intro U ho hs
  obtain ⟨p,hp⟩ := h
  by_contra he
  have hu : U ⊆ Z := fun x hx => by
    by_contra hn
    exact he ⟨x,hx,hn⟩
  have hx := interior_maximal hu ho (hs hp)
  rw [hi] at hx
  exact hx

theorem shrink {P : X → Prop} (h : ∀ᶠ x in punctured Z,P x)
    {U : Set X} (hu : U ∈ 𝓝ˢ Z) :
    ∃ V : Set X, IsOpen V ∧ Z ⊆ V ∧ V ⊆ U ∧ ∀ x ∈ V \ Z,P x := by
  obtain ⟨V,ho,hs,hv⟩ := eventually_punctured.mp h
  obtain ⟨W,hw,hz,hsub⟩ := mem_nhdsSet_iff_exists.mp hu
  exact ⟨V ∩ W,ho.inter hw,subset_inter hs hz,inter_subset_right.trans hsub,
    fun x hx => hv x ⟨hx.1.1,hx.2⟩⟩

def Diverges (Z : Set X) (ψ : X → ℝ) : Prop := Tendsto ψ (punctured Z) atTop

theorem diverges_iff {U : Set X} (hu : U ∈ 𝓝ˢ Z) :
    Diverges Z ψ ↔ ∀ A : ℝ,∃ V : Set X, IsOpen V ∧ Z ⊆ V ∧ V ⊆ U ∧
      ∀ x ∈ V \ Z, A < ψ x := by
  constructor
  · exact fun h A => shrink (h.eventually (eventually_gt_atTop A)) hu
  intro h
  apply tendsto_atTop.mpr
  intro A
  obtain ⟨V,ho,hs,_,hp⟩ := h A
  exact eventually_punctured.mpr ⟨V,ho,hs,fun x hx => (hp x hx).le⟩

theorem Diverges.positive (h : Diverges Z ψ) : ∀ᶠ x in punctured Z,0 < ψ x :=
  h.eventually (eventually_gt_atTop 0)

def BoundedAbove (Z : Set X) (u : X → ℝ) : Prop := ∃ M : ℝ,∀ᶠ x in punctured Z,u x ≤ M

def Constant (Z : Set X) (u : X → ℝ) : Prop := ∃ M : ℝ,∀ᶠ x in punctured Z,u x = M

theorem Diverges.unbounded [NeBot (punctured Z)] (h : Diverges Z ψ) : ¬ BoundedAbove Z ψ := by
  rintro ⟨M,hM⟩
  obtain ⟨x,hx,hx'⟩ := (hM.and (h.eventually (eventually_gt_atTop M))).exists
  exact hx.not_gt hx'

/-- ANNS V.4.1, including the absolute value in the numerator. -/
def Slower (Z : Set X) (u ψ : X → ℝ) : Prop :=
  ∀ ε : ℝ,0 < ε → ∀ᶠ x in punctured Z,|u x| ≤ ε * ψ x

theorem slower_iff {U : Set X} (hu : U ∈ 𝓝ˢ Z) :
    Slower Z u ψ ↔ ∀ ε : ℝ,0 < ε → ∃ V : Set X,IsOpen V ∧ Z ⊆ V ∧ V ⊆ U ∧
      ∀ x ∈ V \ Z,|u x| ≤ ε * ψ x := by
  constructor
  · exact fun h ε hε => shrink (h ε hε) hu
  intro h ε hε
  obtain ⟨V,ho,hs,_,hp⟩ := h ε hε
  exact eventually_punctured.mpr ⟨V,ho,hs,hp⟩

end
end ANNS.ChapterV
