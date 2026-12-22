module

public import ANNSUedaBridge.FormalCylinderPolynomials

/-! # ANNS IV.2.10. Holomorphic coefficients and the finite-order local criterion -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false

open scoped Classical
namespace FormalCylinder

open Oka Oka.HolGerm Oka.Grauert.Coordinate
open FormalDisc FormalPrinciple.Change Tower
variable {d r n m l : ℕ}

variable {X : Type} [TopologicalSpace X] {B : X → E d} {x : X}

open ANNS.FormalPowerSeries

abbrev Index (r : ℕ) := Fin r →₀ ℕ

theorem same_coeff {s t : PS r (G d)} {a : Index r} (u : a.degree ≤ n)
    (h : (block d r).truncation n s = (block d r).truncation n t) :
    s.coeff a = t.coeff a := by
  have v : s-t ∈ RingHom.ker ((block d r).truncation n) := by
    rw [RingHom.mem_ker,map_sub,h,sub_self]
  rw [Block.truncation_kernel,mem_variablesIdeal_pow_iff] at v
  have p := v a (Nat.lt_succ_of_le u)
  rwa [map_sub,sub_eq_zero] at p

def JetRegular (B : X → E d) (x : X) (T : X → PS r (G d)) : Prop :=
  ∀ n, ∃ v : regular (along B r) x,
    ∀ᶠ z in 𝓝 x, cut r n v z = (block d r).truncation n (T z)

/-- The reverse implication is local at a center x and concerns one
coefficient at a time. A lift of the coefficients at x is used only
through its truncation of the specified order. -/
theorem coefficient_regular {T : X → PS r (G d)} (hB : Continuous B)
    (h : JetRegular B x T) (a : Index r) :
    (fun z => (T z).coeff a) ∈ regular B x := by
  obtain ⟨v,hv⟩ := h a.degree
  obtain ⟨s,e⟩ := map_onto (read_surjective hB x) (T x)
  have k : cut r a.degree v x = cut r a.degree (realize a.degree s) x := by
    rw [realize_jet,e]
    exact hv.self_of_nhds
  apply regular_congr (s.coeff a).property
  filter_upwards [near_cut hB k,hv] with z hz he
  rw [he,realize_jet] at hz
  exact same_coeff (le_refl a.degree) hz.symm

theorem jet_regular {T : X → PS r (G d)}
    (h : ∀ a : Index r, (fun z => (T z).coeff a) ∈ regular B x) : JetRegular B x T := by
  let s : PS r (regular B x) := fun a => ⟨_,h a⟩
  intro n
  refine ⟨realize n s,Eventually.of_forall fun z => ?_⟩
  rw [realize_jet]
  exact congrArg ((block d r).truncation n) (MvPowerSeries.ext fun _ => rfl)

theorem criterion (hB : Continuous B) (x : X) (T : X → PS r (G d)) :
    JetRegular B x T ↔
      ∀ a : Index r, (fun z => (T z).coeff a) ∈ regular B x :=
  ⟨coefficient_regular hB,jet_regular⟩

end FormalCylinder
end
end ANNS.ChapterIV.JetTopology
