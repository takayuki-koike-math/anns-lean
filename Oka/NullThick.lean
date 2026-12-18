module

public import Oka.NullReduced

/-! Lift radical membership through a nilpotent kernel. No choice of complex scalars on the thickening is required. -/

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

theorem up_to_nil {A Z : Type} [CommRing A] [Ring Z] (r : A →+* Z)
    (hn : ∀ a ∈ RingHom.ker r, IsNilpotent a) (I : Ideal A)
    {x y : A} {n : ℕ} (e : r x ^ n = r y) (h : y ∈ I) : x ∈ I.radical := by
  have t : x ^ n - y ∈ I.radical := by
    obtain ⟨k,hk⟩ := hn (x ^ n - y) (by rw [RingHom.mem_ker,map_sub,map_pow,e,sub_self])
    exact Ideal.mem_radical_iff.mpr ⟨k,by rw [hk]; exact I.zero_mem⟩
  have u : x ^ n ∈ I.radical := (sub_add_cancel (x^n) y ▸ I.radical.add_mem t (Ideal.le_radical h))
  exact I.radical_isRadical (Ideal.mem_radical_iff.mpr ⟨n,u⟩)

abbrev generated (f : J → Coeff S U) (hp : p ∈ U) :=
  Ideal.span (range fun i => germ S hp (f i))

def VanishesOn (f : J → Coeff S U) (g : Coeff S U) : Prop :=
  ∀ y : U, (∀ j, B.ev y (D.map U (f j)) = 0) → B.ev y (D.map U g) = 0

include b in
theorem member (hp : p ∈ U) (f : J → Coeff S U) (g : Coeff S U) (h : VanishesOn D f g) :
    let _ := StalkRing.ring D p
    germ S hp g ∈ (generated f hp).radical := by
  let _ := StalkRing.ring D p
  obtain ⟨n,_,c,hc⟩ := reduced b hp (fun j => D.map U (f j)) (D.map U g) h
  choose a ha using fun j => reduce_onto D p (c j)
  have he : reduce D p (germ S hp g) ^ n = reduce D p (∑ j, a j * germ S hp (f j)) := by
    simp only [reduce_germ,map_sum,map_mul,ha,hc]
  exact up_to_nil (reduce D p) (kernel_nil D p) _ he
    (Ideal.mem_span_range_iff_exists_fun.mpr ⟨a,rfl⟩)
end Oka.Grauert.Nullstellensatz
