module

public import Oka.ComponentsAlong

/-! Comparison with a local family generating the vanishing sheaf, and invariance under replacing the set by one with the same germ. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Components
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule AnalyticSets
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y} {p : Y}
variable (D : Thickening S B) (b : Atlas B)
variable (c : ℂ →+* Coeff S ⊤) {E F Z L : Set Y} {T : Type}

theorem along_eq {J : Type} [Fintype J] (hp : p ∈ U)
    (s : J → Sec (Nullstellensatz.sheaf D E) U) (k : Stein.Thickening.Generates _ s) :
    along D E p = Nullstellensatz.generated (fun j => (s j).val) hp := by
  ext x
  obtain ⟨V,i,hv,v,rfl⟩ := StalkRing.repr x hp
  rw [along_iff D hv,← Nullstellensatz.restricted _ i hv]
  exact (near_ideal D _ (k.cut i) hv v).symm

theorem along_congr (e : ∀ᶠ y in 𝓝 p, y ∈ E ↔ y ∈ F) :
    along D E p = along D F p := by
  ext x
  obtain ⟨V,_,hv,v,rfl⟩ := StalkRing.repr x (show p ∈ (⊤ : Opens Y) from trivial)
  rw [along_iff D hv,along_iff D hv]
  exact eventually_congr (e.mono fun _ h => by rw [h])

theorem radical_along (E : Set Y) (p : Y) :
    let _ := StalkRing.ring D p
    (along D E p).IsRadical := by
  let _ := StalkRing.ring D p
  dsimp only
  intro x h
  obtain ⟨n,e⟩ := Ideal.mem_radical_iff.mp h
  obtain ⟨V,_,hv,v,rfl⟩ := StalkRing.repr x (show p ∈ (⊤ : Opens Y) from trivial)
  rw [← map_pow,along_iff] at e
  apply (along_iff D hv _).mpr
  filter_upwards [e] with y hy t k
  have w := hy t k
  rw [map_pow,map_pow] at w
  exact eq_zero_of_pow_eq_zero w
end Oka.Grauert.Components
