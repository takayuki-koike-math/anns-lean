module

public import Oka.NullStalkIdeal

/-! Containment of a finitely generated ideal in an ideal given by holomorphic equations persists on a neighbourhood. Apply this to a power of a finitely generated ideal. -/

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
variable {Z : Set Y} {I : Type} [Fintype I]
variable (f : J → Coeff S ⊤)

abbrev sectionRing (U : Opens Y) : CommRing (Coeff S U) :=
  { (inferInstance : Ring (Coeff S U)) with mul_comm := D.comm }

theorem spread (hp : p ∈ U) (g : Coeff S U)
    (h : germ S hp g ∈ idealAt f p) :
    ∀ᶠ y in 𝓝 p, ∀ hy : y ∈ U, germ S hy g ∈ idealAt f y := by
  obtain ⟨V,i,hv,c,e⟩ := (combination hp (fun j => ρ S le_top (f j)) g).mp
    (by rw [restricted]; exact h)
  filter_upwards [V.isOpen.mem_nhds hv] with y h hy
  have t := (combination hy (fun j => ρ S le_top (f j)) g).mpr ⟨V,i,h,c,e⟩
  rw [restricted] at t
  exact t

theorem spread_ideal (hp : p ∈ U) (K : Ideal (Coeff S U)) (hk : K.FG)
    (h : Ideal.map (germ S hp) K ≤ idealAt f p) :
    ∀ᶠ y in 𝓝 p, ∀ hy : y ∈ U, Ideal.map (germ S hy) K ≤ idealAt f y := by
  obtain ⟨s,hs⟩ := hk
  change Ideal.span (s : Set (Coeff S U)) = K at hs
  rw [← hs,Ideal.map_le_iff_le_comap,Ideal.span_le] at h
  have e := Filter.eventually_all.mpr fun i : s =>
    spread f hp i.val (h i.property)
  filter_upwards [e] with y hy k
  rw [← hs,Ideal.map_le_iff_le_comap,Ideal.span_le]
  exact fun a ha => hy ⟨a,ha⟩ k

omit [Fintype I] in
theorem map_generated (t : I → Coeff S U) (hp : p ∈ U) (n : ℕ) :
    let _ := sectionRing D U
    let _ := StalkRing.ring D p
    Ideal.map (germ S hp) (Ideal.span (range t) ^ n) = generated t hp ^ n := by
  let _ := sectionRing D U
  let _ := StalkRing.ring D p
  dsimp only
  rw [Ideal.map_pow,Ideal.map_span,← Set.range_comp]
  rfl

include D in
theorem spread_power (hp : p ∈ U) (t : I → Coeff S U) (n : ℕ)
    (h : generated t hp ^ n ≤ idealAt f p) :
    ∀ᶠ y in 𝓝 p, ∀ hy : y ∈ U, generated t hy ^ n ≤ idealAt f y := by
  let _ := sectionRing D U
  have ht : (Ideal.span (range t)).FG := Submodule.fg_span (finite_range t)
  have he := spread_ideal f hp (Ideal.span (range t) ^ n) (Ideal.FG.pow ht)
    ((map_generated D t hp n).le.trans h)
  exact he.mono fun y e hy => (map_generated D t hy n).ge.trans (e hy)
end Oka.Grauert.Nullstellensatz
