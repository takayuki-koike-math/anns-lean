module

public import Oka.NullGlobal

/-! On compact sets the exponents can be chosen uniformly. The result controls membership in the ideal at each point and does not require a global Stein hypothesis. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Nullstellensatz
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y} {p : Y} {J : Type} [Fintype J]
variable (D : Thickening S B) (b : Atlas B)
variable (f : J → Coeff S ⊤) (g : Coeff S ⊤)

def zeroSet (f : J → Coeff S ⊤) := {y | ∀ j, Parameter.value D (f j) y = 0}

omit [Fintype J] in
theorem zeroSet_iff : VanishesOn D f g ↔ ∀ y ∈ zeroSet D f, Parameter.value D g y = 0 :=
  ⟨fun h y => h ⟨y,trivial⟩,fun h y => h y.val⟩

theorem near_power (p : Y) (n : ℕ)
    (h : global S p g ^ n ∈ idealAt f p) :
    ∀ᶠ y in 𝓝 p, global S y g ^ n ∈ idealAt f y := by
  have e : global S p (g ^ n) ∈ idealAt f p := by rwa [map_pow]
  obtain ⟨V,i,hv,c,t⟩ := (combination trivial f (g ^ n) (p := p)).mp e
  filter_upwards [V.isOpen.mem_nhds hv] with y hy
  rw [← map_pow]
  exact (combination trivial f (g ^ n) (p := y)).mpr ⟨V,i,hy,c,t⟩

include b
omit [Fintype J] in
theorem away (p : Y) (h : p ∉ zeroSet D f) : idealAt f p = ⊤ := by
  obtain ⟨j,hj⟩ := not_forall.mp h
  have hu := (unit_iff D b (global S p (f j))).mpr ((eval_global D p (f j)).symm ▸ hj)
  exact (idealAt f p).eq_top_of_isUnit_mem (Ideal.subset_span (mem_range_self j)) hu

theorem compact {K : Set Y} (hK : IsCompact K)
    (h : ∀ p ∈ K, Near D p f g) :
    ∃ n : ℕ, 0 < n ∧ ∀ y ∈ K, global S y g ^ n ∈ idealAt f y := by
  apply hK.induction_on (p := fun L => ∃ n : ℕ, 0 < n ∧
    ∀ y ∈ L, global S y g ^ n ∈ idealAt f y)
  · exact ⟨1,Nat.one_pos,by simp⟩
  · rintro L T i ⟨n,hn,e⟩
    exact ⟨n,hn,fun y hy => e y (i hy)⟩
  · rintro L T ⟨n,hn,e⟩ ⟨m,_,k⟩
    refine ⟨max n m,hn.trans_le (le_max_left _ _),?_⟩
    rintro y (hy|hy)
    · exact (idealAt f y).pow_mem_of_pow_mem (e y hy) (le_max_left _ _)
    · exact (idealAt f y).pow_mem_of_pow_mem (k y hy) (le_max_right _ _)
  · intro p hp
    let _ := StalkRing.ring D p
    obtain ⟨n,e⟩ := Ideal.mem_radical_iff.mp ((local_iff D b trivial f g (p := p)).mpr (h p hp))
    have t := near_power f g p (n+1)
      ((idealAt f p).pow_mem_of_pow_mem e (Nat.le_succ _))
    exact ⟨_,mem_nhdsWithin_of_mem_nhds t,n+1,Nat.succ_pos _,fun _ h => h⟩
end Oka.Grauert.Nullstellensatz
