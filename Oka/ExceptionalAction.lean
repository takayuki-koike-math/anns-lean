module

public import Oka.ExceptionalFibre

/-! The germ of a class is compatible with multiplication by a global function. High-order zeros on the finite support annihilate cohomology. -/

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

def Kills (M : SheafOfModules.{0} R) (s : Coeff S ⊤) : Prop :=
  ∀ x : (under M).H q, Sheaf.H.map (Serre.mult M (pull u.σ ⊤ s)) q x = 0

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem germ_action (s : Coeff S ⊤) (x : (under M).H q) (p : Y) :
    sectionGerm u q c M p (Sheaf.H.map (Serre.mult M (pull u.σ ⊤ s)) q x) =
      StalkModule.act (StalkRing.global S p s) (sectionGerm u q c M p x) := by
  let hp : p ∈ (⊤ : Opens Y) := trivial
  change germ c _ hp (Leray.edge u.σ M q _) =
    StalkModule.act (StalkRing.germ S hp s) (germ c _ hp (Leray.edge u.σ M q x))
  rw [StalkModule.act_germ,Leray.edge_smul]

include a b H hf hM

theorem kills_iff (s : Coeff S ⊤) :
    Kills u q M s ↔ ∀ x : Sec (Parameter.image u M q) ⊤, s • x = 0 := by
  have he := Leray.bijective q u a b H hf hM
  constructor
  · intro h x
    obtain ⟨v,rfl⟩ := he.surjective x
    rw [← Leray.edge_smul,h,map_zero]
  · intro h x
    apply he.injective
    rw [map_zero,Leray.edge_smul,h]

include hc i

include d in
theorem kills_of_order (s : Coeff S ⊤) (h : ∀ p ∈ E,
    StalkRing.global S p s ∈ StalkRing.maximal D p ^ length u q c M p) :
    Kills u q M s := by
  intro x
  apply (decomposition u q c a b H hf hM i d).injective
  funext p
  rw [component,component,germ_action,map_zero]
  let _ := StalkRing.ring D p.val
  let _ := StalkModule.structureAt c (Parameter.image u M q) p.val
  have he := annihilation c (Parameter.image u M q) p.val D b
    (grauert_on_support u a b hf hM q).1 (finite_germ u q c a b hf hM hc i d p.val)
  change StalkModule.act (StalkRing.global S p.val s) (sectionGerm u q c M p.val x) ∈
    (⊥ : Submodule (StalkRing.stalk S p.val) (G c (Parameter.image u M q) p.val))
  rw [← he]
  exact Submodule.smul_mem_smul (h p.val p.property)
    (Submodule.mem_top : sectionGerm u q c M p.val x ∈ (⊤ : Submodule (StalkRing.stalk S p.val)
      (G c (Parameter.image u M q) p.val)))

theorem kills_power (he : E.Finite) (s : Coeff S ⊤) (h : ∀ p ∈ E, Parameter.value D s p = 0)
    {n : ℕ} (hn : hdim u q c M ≤ n) :
    Kills u q M (s^n) := by
  apply kills_of_order u q c a b H hf hM hc i (Leray.isolated_of he.isClosed he.isDiscrete)
  intro p hp
  rw [map_pow]
  apply Ideal.pow_le_pow_right ((length_le u q c a b H hf hM hc i he ⟨p,hp⟩).trans hn)
  exact Ideal.pow_mem_pow ((StalkRing.mem_maximal D _).mpr
    ((StalkRing.eval_germ D _ s).trans (h p hp))) n
end Oka.Grauert.Exceptional
