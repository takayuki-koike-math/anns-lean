module

public import Oka.JetInterpolationGenerators
public import Oka.StalkPointCoordinates

/-! On a punctured neighbourhood of p, multiply local generators by powers of coordinates that cut out p. These sections also satisfy the prescribed condition at p. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.JetInterpolation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk StalkRing StalkModule Stein.Thickening LocalRank
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {M N : SheafOfModules.{0} S} {K L E : Set Y} {p y : Y} {U V W : Opens Y}
variable {I J : Type} [Fintype I] [Fintype J]
variable (P : ∀ y, Part c M y) (d : Remmert.Isolated E) (e : ∀ y ∉ E, P y = ⊤)
variable (b : Atlas B) (hM : Coherent S M) (hP : Bounded D c P)

include hP in
omit [Fintype I] [Fintype J] in
theorem power_sections (hp : p ∈ U) (he : ∀ y ∈ U, y ≠ p → P y = ⊤)
    (a : J → Coeff S U) (ha : ∀ y : U, (∀ j, B.ev y (D.map U (a j)) = 0) ↔ y.val = p)
    (i : U ≤ V) (s : I → Sec M V) :
    ∃ n : ℕ, ∀ j l, ∀ (y : Y) (hy : y ∈ U),
      ComplexStalk.germ c M hy (a j ^ n • rst M i (s l)) ∈ P y := by
  obtain ⟨n,hn⟩ := hP p
  refine ⟨n,fun j l y hy => ?_⟩
  by_cases h : y = p
  · subst y
    let _ := StalkRing.ring D p
    let _ := structureAt c M p
    have hv : StalkRing.germ S hp (a j) ∈ maximal D p := by
      rw [mem_maximal,eval_germ]
      exact (ha ⟨p,hp⟩).mpr rfl j
    rw [← act_germ,map_pow]
    apply hn
    exact Submodule.smul_mem_smul (Ideal.pow_mem_pow hv n) Submodule.mem_top
  let _ := structureAt c M y
  rw [he y hy h]
  exact Submodule.mem_top

include b hP
omit [Fintype J] in
theorem punctured (hp : p ∈ U) (he : ∀ y ∈ U, y ≠ p → P y = ⊤)
    (a : J → Coeff S U) (ha : ∀ y : U, (∀ j, B.ev y (D.map U (a j)) = 0) ↔ y.val = p)
    (i : U ≤ V) (s : I → Sec M V) (hs : Thickening.Generates M s) :
    ∃ t : J × I → Sec (constrained c P) U, ∀ (y : Y) (hy : y ∈ U), y ≠ p →
      generates c (constrained c P) y (germs c t hy) := by
  obtain ⟨n,hn⟩ := power_sections D c P hP hp he a ha i s
  let t := fun l : J × I => sectionOf c P (a l.1 ^ n • rst M i (s l.2)) (hn l.1 l.2)
  refine ⟨t,fun y hy h => ?_⟩
  obtain ⟨j,hj⟩ := not_forall.mp (mt (ha ⟨y,hy⟩).mp h)
  have hu : IsUnit (StalkRing.germ S hy (a j)) := by
    rw [StalkRing.unit_iff D b,eval_germ]
    exact hj
  let _ := structureAt c M y
  let _ := structureAt c (constrained c P) y
  apply scaled (FormalComparison.linear c y (inclusion c P))
    (ComplexStalk.injective c (inclusion c P) y) (germs c s (i hy)) (germs c t hy)
    (germs_generate c hs (i hy)) _ (hu.pow n)
  intro l
  refine ⟨(j,l),?_⟩
  change morph c y (inclusion c P) (ComplexStalk.germ c _ hy (t (j,l))) =
    act _ (ComplexStalk.germ c M (i hy) (s l))
  rw [morph_germ]
  change ComplexStalk.germ c M hy (a j ^ n • rst M i (s l)) = _
  rw [← act_germ,map_pow,at_res]
end Oka.Grauert.JetInterpolation
