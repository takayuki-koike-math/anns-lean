module

public import ANNS.ChapterIII.TangentTransition
public import ANNS.ChapterIII.MatrixInertia
public import ANNS.ChapterIII.LeviFlat

/-! # ANNS III.1, p.375. Hypersurface invariants and independence of the defining function -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 570000

namespace ANNS.ChapterIII.Hypersurface

open Complex
open scoped ComplexConjugate Classical

open Matrix ComplexTangent
open scoped Matrix ComplexOrder

open OneOne Wirtinger Asymptotics Filter Set Metric
open scoped Topology ContDiff

open Levi Defining Jacobian

variable {n m r : ℕ} {F : H n → H m} {G : H m → H n} {x : H n} {ρ : H m → ℝ}
  {U : Set (H n)} {V M : Set (H m)}

variable {W : Rect n r} {P : Rect m r} {σ : H n → ℝ}

theorem invariants_pull (hr : ContDiffAt ℝ 2 ρ (F x)) (h : Biholomorphic F G U V)
    (hx : x ∈ U) (hw : Frame (tangent (ρ ∘ F) x) W) (hp : Frame (tangent ρ (F x)) P) :
    (gram (ρ ∘ F) x W.col).rank = (gram ρ (F x) P.col).rank ∧
    inertia (gram (ρ ∘ F) x W.col) = inertia (gram ρ (F x) P.col) := by
  obtain ⟨L,hl,he⟩ := gram_transition hr h hx hw hp
  rw [he]
  exact ⟨Sylvester.rank_pull _ hl,Sylvester.inertia_pull (gram_hermitian hr _) hl⟩

/-- The rank does not require an orientation. The indices use precisely the same-side hypothesis. -/
theorem chart_invariants (hr : Defines M 2 ρ (F x)) (h : Biholomorphic F G U V)
    (hx : x ∈ U) (hs : Defines (U ∩ F ⁻¹' M) 2 σ x)
    (hw : Frame (tangent σ x) W) (hp : Frame (tangent ρ (F x)) P) :
    (gram σ x W.col).rank = (gram ρ (F x) P.col).rank ∧
    ((∀ᶠ z in 𝓝 x, ρ (F z) < 0 ↔ σ z < 0) →
      inertia (gram σ x W.col) = inertia (gram ρ (F x) P.col)) := by
  have ht := defining_pull hr h hx
  obtain ⟨_,_,hz,_,_,_,_,_,hi⟩ := compare_near ht hs univ_mem
  obtain ⟨_,_,he,_⟩ := hi x ⟨hz,ht.mem⟩
  have hw' := hw
  rw [he] at hw'
  obtain ⟨hra,hin⟩ := invariants_pull (Filter.Eventually.self_of_nhds hr.regularity) h hx hw' hp
  exact ⟨((remark_1_13 ht hs).2 r W.col hw'.mem).trans hra,
    fun side ↦ (oriented_inertia ht hs side hw' hw).trans hin⟩

theorem leviFlat_preimage (h : Biholomorphic F G U V) (hm : LeviFlat M) :
    LeviFlat (U ∩ F ⁻¹' M) := by
  rintro x ⟨hx,hfx⟩
  obtain ⟨ρ,hr,hf⟩ := hm (F x) hfx
  exact ⟨ρ ∘ F,defining_pull hr h hx,
    (flatAt_pull (Filter.Eventually.self_of_nhds hr.regularity) h hx).mpr hf⟩

theorem leviFlat_iff (h : Biholomorphic F G U V) (hm : M ⊆ V) :
    LeviFlat (U ∩ F ⁻¹' M) ↔ LeviFlat M := by
  have he : V ∩ G ⁻¹' (U ∩ F ⁻¹' M) = M := by
    ext y
    constructor
    · rintro ⟨hy,_,hf⟩
      change F (G y) ∈ M at hf
      rwa [h.right hy] at hf
    · intro hy
      refine ⟨hm hy,h.symm.map (hm hy),?_⟩
      change F (G y) ∈ M
      rwa [h.right (hm hy)]
  exact ⟨fun ht ↦ he ▸ leviFlat_preimage h.symm ht,leviFlat_preimage h⟩

end ANNS.ChapterIII.Hypersurface
