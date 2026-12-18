module

public import Oka.PerfectVariation

/-! Divisibility of a boundary by a parameter is detected by the first of the two finite matrices. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Perfect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
variable {R : Type} [CommRing R] {I J K L : Type}
variable {C E : Cochains R} {j : ℕ} {P : Ideal R} {t : R}
variable {A : (I → R) →ₗ[R] (J → R)} {B : (J → R) →ₗ[R] (K → R)}

def Saturated (P : Ideal R) (A : (I → R) →ₗ[R] (J → R)) (t : R) : Prop :=
  ∀ v : J → R, (∃ w, Inside P (t • v - A w)) → ∃ w, Inside P (v - A w)

def Cancels (C : Cochains R) (j : ℕ) (t : R) : Prop :=
  ∀ x : C.X (j+1), C.d (j+1) x = 0 → (∃ y, C.d j y = t • x) → ∃ y, C.d j y = x

theorem Cancels.initial (h : Function.Injective (fun x : C.X 1 => t • x)) :
    Cancels C 0 t := by
  rintro x _ ⟨y,hy⟩
  rw [C.start,LinearMap.zero_apply] at hy
  exact ⟨0,by rw [map_zero]; exact h ((smul_zero _).trans hy)⟩

theorem Presents.cancels (s : Presents C j P A B)
    (h : ∀ z : R, t * z ∈ P → z ∈ P) :
    Cancels C j t ↔ Saturated P A t := by
  obtain ⟨F,G,rfl,rfl,s,r⟩ := s
  have := G.finite
  constructor
  · rintro u a ⟨w,hw⟩
    have he := hw.map G.out
    rw [map_sub,map_smul,s.square,sub_zero] at he
    have m := he.principal h
    apply (s.boundary r.kills m).mp
    apply u _ (r.cycle m)
    rw [← map_smul]
    exact (s.boundary r.kills (by rw [map_smul]; exact he)).mpr ⟨w,hw⟩
  · rintro u x hx ⟨y,hy⟩
    obtain ⟨v,b,hb,hv⟩ := r.represent x hx
    change C.X j at b
    change x = C.d j b + G.lift v at hb
    have he : ∃ y, C.d j y = G.lift (t • v) := by
      refine ⟨y - t • b,?_⟩
      rw [map_sub,hy,hb,map_smul,map_smul,smul_add,add_sub_cancel_left]
    have ht : Inside P (G.out (t • v)) := by
      rw [map_smul]
      exact fun i => P.mul_mem_left t (hv i)
    obtain ⟨z,hz⟩ := (s.boundary r.kills hv).mpr
      (u v ((s.boundary r.kills ht).mp he))
    exact ⟨b+z,by rw [map_add,hz,hb]⟩
end Oka.Grauert.Perfect
