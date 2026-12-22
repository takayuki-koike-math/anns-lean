module

public import ANNS.ChapterIII.VertexMotion

/-! # A face orbit determines a face inside each old simplex

A permutation may carry one old simplex to a disjoint simplex. The only
requirement is that two vertices of one old simplex in the same orbit
must already be equal.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

open Set Function Topology ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.Triangulations

variable {ι : Type} {X : Type} [TopologicalSpace X] {K : PreAbstractSimplicialComplex ι}


namespace Motion

open Nested
variable {κ : Type} {s t : Finset ι} {x y : ι → ℝ}
    {σ τ : Finset (Finset ι)} {w z : Finset ι → ℝ}


variable {G : Subgroup (Equiv.Perm ι)} {e d : Equiv.Perm ι}


theorem lift_mul (e d : Equiv.Perm ι) (s : Finset ι) :
    lift (e*d) s = lift e (lift d s) := by
  rw [lift,lift,lift,Equiv.finsetCongr_apply,Equiv.finsetCongr_apply,
    Equiv.finsetCongr_apply,Finset.map_map]
  rfl

theorem lift_one (s : Finset ι) : lift (1 : Equiv.Perm ι) s = s := by
  ext i
  rw [lift,Equiv.finsetCongr_apply,Finset.mem_map_equiv]
  rfl

def tag (G : Subgroup (Equiv.Perm ι)) (s : Finset ι) :=
  {t | ∃ e ∈ G, lift e s = t}

theorem tag_lift (he : e ∈ G) (s : Finset ι) : tag G (lift e s) = tag G s := by
  ext t
  constructor
  · rintro ⟨d,hd,rfl⟩
    exact ⟨d*e,G.mul_mem hd he,lift_mul d e s⟩
  rintro ⟨d,hd,rfl⟩
  exact ⟨d*e⁻¹,G.mul_mem hd (G.inv_mem he),by rw [← lift_mul,mul_assoc,inv_mul_cancel,mul_one]⟩

theorem tag_iff : tag G s = tag G t ↔ ∃ e ∈ G, lift e s = t :=
  ⟨fun h => show t ∈ tag G s by rw [h]; exact ⟨1,G.one_mem,lift_one t⟩,
    by rintro ⟨e,he,rfl⟩; exact (tag_lift he _).symm⟩

theorem tag_card (he : tag G s = tag G t) : s.card = t.card := by
  obtain ⟨e,_,rfl⟩ := tag_iff.mp he
  exact (lift_card e s).symm

theorem tag_inj (G : Subgroup (Equiv.Perm ι)) (h : Chain σ) : InjOn (tag G) σ := by
  intro s hs t ht he
  exact Finset.Subset.antisymm (h.sub hs ht (tag_card he).le)
    (h.sub ht hs (tag_card he).ge)

def Separate (G : Subgroup (Equiv.Perm ι)) (s : Finset ι) : Prop :=
  ∀ e ∈ G, ∀ i ∈ s, e i ∈ s → e i = i

theorem Separate.injective {u : Finset ι} (h : Separate G u)
    (hs : s ⊆ u) (ht : t ⊆ u) (he : tag G s = tag G t) : s = t := by
  obtain ⟨e,heG,rfl⟩ := tag_iff.mp he
  apply Finset.eq_of_subset_of_card_le _ (lift_card e s).le
  intro i hi
  have hm := (lift_mem e s i).mpr hi
  exact h e heG i (hs hi) (ht hm) ▸ hm

theorem box_tag (G : Subgroup (Equiv.Perm ι))
    (hs : s ∈ σ) (ht : t ∈ τ) (hl : ∀ a ∈ σ, a ⊆ s) (hl' : ∀ b ∈ τ, b ⊆ t)
    (he : σ.image (tag G) = τ.image (tag G)) :
    tag G s = tag G t := by
  obtain ⟨a,ha,he'⟩ := Finset.mem_image.mp
    (he ▸ (Finset.mem_image_of_mem (tag G) hs) : tag G s ∈ τ.image (tag G))
  obtain ⟨b,hb,he''⟩ := Finset.mem_image.mp
    (he.symm ▸ (Finset.mem_image_of_mem (tag G) ht) : tag G t ∈ σ.image (tag G))
  have h₁ := Finset.card_le_card (hl b hb)
  have h₂ := tag_card he'
  have h₃ := tag_card he''
  have ha' : a = t := Finset.eq_of_subset_of_card_le (hl' a ha) (by omega)
  exact he'.symm.trans (congrArg _ ha')

theorem align (h : Chain σ) (k : Chain τ) (hs : s ∈ σ) (ht : t ∈ τ)
    (hl : ∀ a ∈ σ, a ⊆ s) (hl' : ∀ b ∈ τ, b ⊆ t)
    (hd : Separate G t) (he : σ.image (tag G) = τ.image (tag G)) :
    ∃ e ∈ G, lift e s = t ∧ lift (lift e) σ = τ := by
  obtain ⟨e,he',heq⟩ := tag_iff.mp (box_tag G hs ht hl hl' he)
  refine ⟨e,he',heq,Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro b hb
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hb
    obtain ⟨u,hu,hu'⟩ := Finset.mem_image.mp
      (he ▸ (Finset.mem_image_of_mem (tag G) ha) : tag G a ∈ τ.image (tag G))
    have hu'' := hd.injective (hl' _ hu) ((lift_sub e (hl _ ha)).trans heq.subset)
      (hu'.trans (tag_lift he' _).symm)
    exact hu'' ▸ hu
  rw [lift_card,← Finset.card_image_of_injOn (tag_inj G k),
    ← Finset.card_image_of_injOn (tag_inj G h),he]

end Motion
end ANNS.ChapterIII.Triangulations
