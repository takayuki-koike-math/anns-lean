module

public import Oka.ExceptionalAction

/-! The zero set on the support is exactly the radical of the cohomological annihilator when the higher cohomology group is finite-dimensional. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Exceptional
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Serre ComplexStalk
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable (q : ℕ) (c : ℂ →+* Coeff S ⊤) {E : Set Y} {p : Y}
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (b : Atlas B) (H : IsStein B)
variable (hf : ProperSupport f M) (hM : Coherent R M)
variable (hc : (D.map ⊤).comp c = b.scalars)
variable (i : moduleSupport (Parameter.image u M q) ⊆ E) (d : Remmert.Isolated E)

include a b H hf hM hc

theorem value_zero_of_kills (s : Coeff S ⊤) (h : Kills u q M s)
    (p : Y) (hp : p ∈ moduleSupport (Parameter.image u M q)) :
    Parameter.value D s p = 0 := by
  let L := Parameter.image u M q
  have hL := grauert_on_support u a b hf hM q
  have hd := LocalRank.finite D c L p b hc hL.1
  have hpos : 0 < Module.finrank ℂ (LocalRank.space D c L p) :=
    Nat.pos_iff_ne_zero.mpr (fun e => (LocalRank.size_zero D c L p b hc hL.1).mp e hp)
  have := Module.finrank_pos_iff.mp hpos
  obtain ⟨z,hz⟩ := exists_ne (0 : LocalRank.space D c L p)
  obtain ⟨x,rfl⟩ := Leray.value_onto D c b hc H hL p z
  let _ := sectionsModule c L
  have e := Leray.value_product D c b hc (D.map ⊤ s) x (s • x) (D.q_smul s x) p
  rw [(kills_iff u q a b H hf hM s).mp h x,map_zero] at e
  exact (smul_eq_zero.mp e.symm).resolve_right hz

theorem radical (hfin : Leray.FiniteH ((pull u.σ ⊤).comp c) M q) (s : Coeff S ⊤) :
    (∃ n : ℕ, Kills u q M (s^n)) ↔
      ∀ p ∈ moduleSupport (Parameter.image u M q), Parameter.value D s p = 0 := by
  constructor
  · rintro ⟨n,h⟩ p hp
    have e := value_zero_of_kills u q c a b H hf hM hc _ h p hp
    simp only [Parameter.value,Functions.val,map_pow] at e
    exact eq_zero_of_pow_eq_zero e
  · intro h
    have he := (Leray.finite_iff q u a b H hf hM c hc).mp hfin
    exact ⟨_,kills_power u q c a b H hf hM hc Subset.rfl he s h le_rfl⟩
end Oka.Grauert.Exceptional
