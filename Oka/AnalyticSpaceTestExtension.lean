module

public import Oka.AnalyticSpaceTestAmbient
public import Oka.ProductGermExtension
public import Oka.ArtinSquareNilpotence

/-! An extension to product germs of two local maps to an Artin ring is local. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Normalize AnalyticGerm


namespace Infinitesimal
variable {X Y Z W : AnalyticSpace}
variable {U V : Type} [TopologicalSpace U] [TopologicalSpace V]
variable {A : Functions U} {B : Functions V}

open IsLocalRing Cartesian ProductGerm
variable {C : Type} [CommRing C] [IsLocalRing C]
variable {x : U} {y : V} (a : Atlas A) (b : Atlas B)
variable (α : baseStalk A x →+* C) (β : baseStalk B y →+* C)
variable (l : IsLocalHom α) (r : IsLocalHom β)

include a in
theorem local_map (l : IsLocalHom α) {s : baseStalk A x} (h : s ∈ maximalAt A x) :
    α s ∈ maximalIdeal C := by
  let _ : IsLocalRing (baseStalk A x) := StalkRing.isLocal (unthick A) a x
  rw [maximalAt,maximal_eq (unthick A) a x] at h
  have m : maximalIdeal (baseStalk A x) ≤ Ideal.comap α (maximalIdeal C) :=
    ((local_hom_tfae α).out 1 4).mp l
  exact m h

include l r in
theorem product_local (θ : P a b x y →+* C)
    (h : ∀ s, θ (ProductGerm.fst a b x y s) = α s)
    (k : ∀ t, θ (ProductGerm.snd a b x y t) = β t) : IsLocalHom θ := by
  let _ : IsLocalRing (P a b x y) := StalkRing.isLocal (unthick (product a b)) (Cartesian.atlas a b) (x,y)
  suffices maximalIdeal (P a b x y) ≤ Ideal.comap θ (maximalIdeal C) from
    ((local_hom_tfae θ).out 4 1).mp this
  rw [← maximal_eq (unthick (product a b)) (Cartesian.atlas a b) (x,y)]
  have w : over a b x y ≤ Ideal.comap θ (maximalIdeal C) := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro t ht
    rw [Ideal.mem_comap,Ideal.mem_comap,k]
    exact local_map b β r ht
  intro s hs
  have d : θ (s - ProductGerm.fst a b x y (atRight a b x y s)) ∈ maximalIdeal C :=
    w (slice_difference a b s)
  rw [map_sub,h] at d
  have m : atRight a b x y s ∈ maximalAt A x := by
    obtain ⟨f,hf⟩ := represents s
    exact (rep_atRight a b hf).eval.trans (hf.eval.symm.trans ((mem_maximal _ _).mp hs))
  have j := (maximalIdeal C).add_mem d (local_map a α l m)
  rw [sub_add_cancel] at j
  exact j

include l r in
theorem artin_extension [IsArtinianRing C]
    (e : ∀ z : ℂ, α (scalar a x z) = β (scalar b y z)) :
    ∃ θ : P a b x y →+* C, IsLocalHom θ ∧
      (∀ s, θ (ProductGerm.fst a b x y s) = α s) ∧
        ∀ t, θ (ProductGerm.snd a b x y t) = β t := by
  let _ : IsLocalRing (baseStalk B y) := StalkRing.isLocal (unthick B) b y
  obtain ⟨n,hn⟩ := ArtinSquare.kills_power β r
  have j : maximalAt B y ^ n ≤ RingHom.ker β := by
    rw [maximalAt,maximal_eq (unthick B) b y]
    exact hn
  obtain ⟨θ,⟨h,k⟩,_⟩ := ProductGerm.extension a b α β e j
  exact ⟨θ,product_local a b α β l r θ h k,h,k⟩
end Infinitesimal
end Oka.Grauert.AnalyticSpace
