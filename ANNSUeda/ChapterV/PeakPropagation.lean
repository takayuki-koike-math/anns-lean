module

public import ANNSUeda.ChapterV.ConnectedEnd

/-! # ANNS V.4.6(ii). Propagate the peak value on a connected punctured germ. -/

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

variable {U K L : Set X} {Y : Type} [LinearOrder Y] {f : X → Y} {x : X} {M : Y}

theorem open_lt (ho : IsOpen U) (hu : UpperSemicontinuousOn f U) (M : Y) :
    IsOpen {x | x ∈ U ∧ f x < M} := by
  obtain ⟨V,hv,he⟩ := upperSemicontinuousOn_iff_preimage_Iio.mp hu M
  change IsOpen (U ∩ f ⁻¹' Iio M)
  rw [he]
  exact ho.inter hv

theorem compact_ge (hk : IsCompact K) (hu : UpperSemicontinuousOn f K) (M : Y) :
    IsCompact {x | x ∈ K ∧ M ≤ f x} := by
  obtain ⟨V,hv,he⟩ := upperSemicontinuousOn_iff_preimage_Ici.mp hu M
  change IsCompact (K ∩ f ⁻¹' Ici M)
  rw [he]
  exact hk.inter_right hv

theorem peak_dichotomy (hc : ConnectedEnd Z) (hz : IsClosed Z)
    (hi : Z ⊆ interior K) (hu : UpperSemicontinuousOn f (K \ Z))
    (hm : ∀ x ∈ K \ Z,f x ≤ M)
    (hl : ∀ x ∈ interior K \ Z,IsLocalMax f x → ∀ᶠ y in 𝓝 x,f y = f x) :
    (∀ᶠ x in punctured Z,f x = M) ∨ (∀ᶠ x in punctured Z,f x < M) := by
  let D := interior K \ Z
  have ho : IsOpen D := isOpen_interior.sdiff hz
  have hs : D ⊆ K \ Z := fun _ hx => ⟨interior_subset hx.1,hx.2⟩
  have h₁ : IsOpen {x | x ∈ D ∧ f x = M} := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨hx,he⟩
    have hmax : IsLocalMax f x := by
      filter_upwards [ho.mem_nhds hx] with y hy
      exact (hm y (hs hy)).trans_eq he.symm
    filter_upwards [ho.mem_nhds hx,hl x hx hmax] with y hy hh using ⟨hy,hh.trans he⟩
  have h₂ := open_lt ho (hu.mono hs) M
  have h := hc _ _ h₁ h₂
    (Set.disjoint_left.mpr fun _ he hh => hh.2.ne he.2)
  have hd : ∀ᶠ x in punctured Z,x ∈ D :=
    mem_punctured (isOpen_interior.mem_nhdsSet.mpr hi)
  refine (h ?_).imp (fun hh => hh.mono fun _ hx => hx.2) (fun hh => hh.mono fun _ hx => hx.2)
  filter_upwards [hd] with x hx
  exact (hm x (hs hx)).eq_or_lt.imp (fun he => ⟨hx,he⟩) (fun hh => ⟨hx,hh⟩)

end
end ANNS.ChapterV
