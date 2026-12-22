module

public import ANNSUedaBridge.AdicHolApprox
public import ANNSUedaBridge.AdicHolSheaf

/-! # ANNS IV.2.20–24. Divisibility by a power of the transverse coordinate is reflected on the stalk -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

open CategoryTheory Opposite
open scoped Classical
namespace CommonDomain
open ANNS.HolomorphicGerm
variable {U V W : Opens ℂ} {c : ℂ}

open PowerSeries

def localMap (h : c ∈ U) : PowerSeries (Hol U) →+* formal.stalk c :=
  (formal.germ U c h).hom

def w (c : ℂ) : formal.stalk c := localMap (U:=⊤) (c:=c) trivial X

def ideal (c : ℂ) : Ideal (formal.stalk c) := Ideal.span {w c}

theorem compare_w (c : ℂ) : compare c (w c) = X :=
  (compare_germ _ _).trans (map_X _)

theorem local_w (h : c ∈ U) : localMap h X = w c := by
  apply compare_injective
  rw [compare_w]
  exact (compare_germ h _).trans (map_X _)

theorem reflect (n : ℕ) (x : formal.stalk c)
    (e : X ^ n ∣ compare c x) : (w c) ^ n ∣ x := by
  obtain ⟨U,h,a,rfl⟩ := formal.exists_germ_eq x
  obtain ⟨V,k,i,t⟩ := disc h
  let j : V ⟶ U := homOfLE i
  rw [← formal.germ_res_apply j c k a] at e ⊢
  let b : PowerSeries (Hol V) := formal.map j.op a
  have d : X ^ n ∣ PowerSeries.map (toGerm k) b := by
    rw [← compare_germ];exact e
  have u : X ^ n ∣ b := by
    apply X_pow_dvd_iff.mpr
    intro m hm
    apply determined k t
    rw [map_zero,← coeff_map]
    exact X_pow_dvd_iff.mp d m hm
  have y := map_dvd (localMap k) u
  rw [map_pow,local_w] at y
  exact y

theorem orders (n : ℕ) (x : formal.stalk c) :
    x ∈ ideal c ^ n ↔ compare c x ∈ transverse c ^ n := by
  rw [ideal,transverse,Ideal.span_singleton_pow,Ideal.span_singleton_pow,
    Ideal.mem_span_singleton,Ideal.mem_span_singleton]
  refine ⟨fun h => ?_,reflect n x⟩
  have t := map_dvd (compare c) h
  rwa [map_pow,compare_w] at t

end CommonDomain
end
end ANNS.ChapterIV.JetTopology
