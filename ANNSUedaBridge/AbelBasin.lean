module

public import ANNSUedaBridge.AbelEntry

/-! # ANNS III.3.16. The petals capture precisely the orbits tending to zero through nonzero points. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

namespace Fatou
variable {f E : ℂ → ℂ} {x y z w : ℂ} {R C p : ℝ} {n m k : ℕ} {ε : ℕ → ℝ}

variable {N : ℕ} {r : ℝ}

variable {a d e : ℂ} {F : ℂ → ℂ}
open Parabolic

/-- Every orbit tending to zero through nonzero points eventually stays in
a unique petal, for every cutoff giving a flower. -/
theorem Flower.captures {U : Set ℂ} (h : Flower F k a U R)
    (p : Parabolic F k a) (ht : Tendsto (fun n : ℕ => F^[n] z) atTop (𝓝[≠] 0)) :
    ∃! d, d ∈ directions k a ∧
      ∀ᶠ (n : ℕ) in atTop, F^[n] z ∈ branch k d '' Half R := by
  have t := (escape_of_return p ht).eventually (half_right R)
  obtain ⟨n,hn,hy⟩ := (t.and (ht.eventually self_mem_nhdsWithin)).exists
  obtain ⟨d,hd,v⟩ := (h.cover _ hy).mp hn
  have s : ∀ᶠ (m : ℕ) in atTop, F^[m] z ∈ branch k d '' Half R := by
    filter_upwards [eventually_ge_atTop n] with m hm
    have w := (h.petals d hd).maps.iterate (m-n) v
    rwa [← iterate_add_apply,Nat.sub_add_cancel hm] at w
  refine ⟨d,⟨hd,s⟩,?_⟩
  rintro e ⟨he,t⟩
  by_contra u
  obtain ⟨_,x,y⟩ := (t.and s).exists
  exact Set.disjoint_left.mp (h.disjoint e he d hd u) x y

theorem Flower.converges_iff {U : Set ℂ} (h : Flower F k a U R)
    (p : Parabolic F k a) :
    Tendsto (fun n : ℕ => F^[n] z) atTop (𝓝[≠] 0) ↔
    ∃ d ∈ directions k a, ∃ n : ℕ, F^[n] z ∈ branch k d '' Half R := by
  constructor
  · intro t
    obtain ⟨d,⟨hd,s⟩,_⟩ := h.captures p t
    exact ⟨d,hd,s.exists⟩
  rintro ⟨d,hd,n,v⟩
  have b := h.petals d hd
  apply (tendsto_add_atTop_iff_nat n).mp
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simp only [iterate_add_apply]
    exact b.limit _ v
  refine Eventually.of_forall fun m => ?_
  have u := b.maps.iterate m v
  rw [← iterate_add_apply] at u
  obtain ⟨w,_,e⟩ := u
  exact e ▸ branch_ne (dir_ne p.positive p.ne ((mem_directions p.positive).mp hd)) w

end Fatou
end
end ANNS.ChapterIII.Dynamics
