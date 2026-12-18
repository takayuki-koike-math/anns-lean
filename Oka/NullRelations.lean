module

public import Oka.NullIndex

/-! The locus where a germ is outside a finitely generated ideal has analytic equations. The proof uses relations among sections of the structure sheaf and does not require a global coefficient field. -/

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
variable (hS : Coherent S (SheafOfModules.unit S))

def missing (t : J → Coeff S U) (g : Coeff S U) :=
  {p | ∃ hp : p ∈ U, germ S hp g ∉ generated t hp}

include D b hS
theorem equations (t : J → Coeff S U) (g : Coeff S U) (hp : p ∈ U) :
    EquationsAt B (missing t g) p := by
  let s : Option J → Coeff S U := fun j => j.elim g t
  obtain ⟨V,i,hv,I,fi,a,ha,e⟩ := solved (SheafOfModules.unit S) U hS s p hp
  refine ⟨V,hv,I,fi,fun j => D.map V (a j none),fun y => ?_⟩
  let _ := StalkRing.ring D y.val
  constructor
  · rintro ⟨_,h⟩ j
    by_contra hn
    have hu := (unit_iff D b (germ S y.property (a j none))).mpr
      (fun h => hn ((eval_germ D _ _).symm.trans h))
    have hj : (∑ k, a j k * ρ S i (s k)) = 0 := ha j
    rw [Fintype.sum_option] at hj
    have q := congrArg (germ S y.property) hj
    simp only [map_add,map_mul,map_sum,StalkRing.restrict,map_zero] at q
    obtain ⟨z,hz⟩ := hu.exists_left_inv
    have hx : germ S y.property (a j none) * germ S (i y.property) g ∈ generated t (i y.property) := by
      rw [show germ S y.property (a j none) * germ S (i y.property) g =
        -(∑ k, germ S y.property (a j (some k)) * germ S (i y.property) (t k))
        from eq_neg_of_add_eq_zero_left q]
      exact Submodule.neg_mem _ (Ideal.mem_span_range_iff_exists_fun.mpr ⟨_,rfl⟩)
    have k := (generated t (i y.property)).mul_mem_left z hx
    rw [← mul_assoc,hz,one_mul] at k
    exact h k
  intro h
  refine ⟨i y.property,fun ht => ?_⟩
  have kt : germ S y.property (ρ S i g) ∈ generated (fun j => ρ S i (t j)) y.property := by
    rw [StalkRing.restrict,restricted]
    exact ht
  obtain ⟨W,k,hw,c,hc⟩ := (combination _ _ _).mp kt
  simp only [Transfer.rr] at hc
  let z : Option J → Coeff S W := fun j => j.elim (-1) c
  have hz : Equation (SheafOfModules.unit S) s (k.trans i) z := by
    change (∑ j, z j * ρ S (k.trans i) (s j)) = 0
    rw [Fintype.sum_option]
    change (-1) * ρ S (k.trans i) g + ∑ j, c j * ρ S (k.trans i) (t j) = 0
    rw [neg_one_mul,hc,neg_add_cancel]
  obtain ⟨T,l,hl,d,hd⟩ := e W k z hz y.val hw
  have q := congrArg ((B.ev (⟨y.val,hl⟩ : T)).comp (D.map T)) (hd none)
  simp only [RingHom.comp_apply,map_sum,map_mul,D.map_res,B.res,h,mul_zero,
    Finset.sum_const_zero,show z none = -1 from rfl,map_neg,map_one] at q
  exact one_ne_zero (neg_eq_zero.mp q.symm)
end Oka.Grauert.Nullstellensatz
