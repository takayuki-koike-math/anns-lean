module

public import ANNS.ChapterIII.FiberLineCoordinates

/-! # ANNS III.2.205. The four open domains on the actual total space -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2450000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.FiberExpansion.Line

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6400
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open Descent Descent.Frame OrderedCech OrderedCech.Comparison
open Set Function
open scoped Topology
attribute [local instance] OrderedCech.has_ext
open ComplexGeometry ComplexGeometry.AnalyticGeometry
open Potentials.FlatLines
open ANNS.ChapterIII.UedaEstimate.Cech
open Filter ComplexTangent HolBundle
open UedaEstimate UedaEstimate.Cech UedaEstimate.Bundle Laurent
open scoped Bundle
variable {X : TopCat.{0}} {B : ComplexGeometry.Atlas X} {V : X → Type}
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (_root_.Bundle.TotalSpace (H 1) V)]
variable (P : HolBundle.Presentation B V 1)
variable {A D : Opens ℂ} {x : X} {w : ℂ}
variable (u : P.I → Torus) {z : Total V} {a : Edges P.U Torus}
variable {i j : P.I}

def domain (A : Opens ℂ) : Opens (Total V) where
  carrier := {z | ∃ i, z.proj ∈ P.U i ∧ coord P 0 i z ∈ A}
  is_open' := by
    apply isOpen_iff_mem_nhds.mpr
    rintro y ⟨k,hk,hy⟩
    have e := ((coord_good P 0 (i := k) (z := y) hk).continuousAt).eventually
      (A.isOpen.eventually_mem hy)
    filter_upwards [(P.projection y).1.eventually ((P.U k).isOpen.eventually_mem hk),e] with z hz ez
    exact ⟨k,hz,ez⟩

theorem domain_mono (h : A ≤ D) : domain P A ≤ domain P D := by
  rintro y ⟨k,hk,hy⟩
  exact ⟨k,hk,h hy⟩

theorem entire : domain P ⊤ = ⊤ := by
  apply top_unique
  intro y _
  obtain ⟨k,hk⟩ := P.cover y.proj
  exact ⟨k,hk,trivial⟩

theorem coord_norm (i : P.I) (z : Total V) : ‖coord P u i z‖ = ‖P.coeff i z 0‖ := by
  rw [coord,norm_mul,norm_inv,phaseOf,point_norm,inv_one,one_mul]

theorem coord_zero (i : P.I) (z : Total V) : coord P 0 i z = P.coeff i z 0 := by
  have e : phaseOf ((0 : P.I → Torus) i) = 1 := rfl
  rw [coord,e,inv_one,one_mul]

theorem puncture : (domain P Kazama.starPlane : Set (Total V)) =
    {z : Total V | z.snd ≠ 0} := by
  symm
  ext y
  change y.snd ≠ 0 ↔ ∃ i, y.proj ∈ P.U i ∧ coord P 0 i y ∈ Kazama.starPlane
  constructor
  · intro he
    obtain ⟨k,hk⟩ := P.cover y.proj
    refine ⟨k,hk,Kazama.star_mem.mpr fun e => he ?_⟩
    rw [coord_zero] at e
    have d : P.read k y.proj y.snd = 0 := by
      funext l
      rw [Subsingleton.elim l 0]
      exact e
    exact (P.write_read hk y.snd).symm.trans ((congrArg (P.write k y.proj) d).trans (map_zero _))
  rintro ⟨k,_,hk⟩ he
  rw [coord_zero,Kazama.star_mem,Presentation.coeff,he,map_zero] at hk
  exact hk rfl

variable {P}
variable [T2Space X] [SecondCountableTopology X]

theorem Represents.norm_eq (p : Represents P a) (h : P.IsUnitaryFlat)
    (hi : z.proj ∈ P.U i) (hj : z.proj ∈ P.U j) :
    ‖P.coeff i z 0‖ = ‖P.coeff j z 0‖ := by
  rw [← coord_zero,← coord_zero P j z,p.overlap 0 h hi hj,norm_mul,
    unitary _ i j _ hi hj,one_mul]

theorem Represents.mem (p : Represents P a) (h : P.IsUnitaryFlat) (r : Radial A)
    (hi : z.proj ∈ P.U i) : z ∈ domain P A ↔ coord P u i z ∈ A := by
  constructor
  · rintro ⟨j,hj,e⟩
    rw [p.overlap u h hi hj]
    apply r.circular (unitary _ i j _ hi hj)
    rw [coord_zero] at e
    exact r.circular (by rw [norm_inv,phaseOf,point_norm,inv_one]) _ e
  intro he
  refine ⟨i,hi,?_⟩
  rw [coord_zero]
  have k := r.circular (point_norm (u i)) _ he
  rwa [coord,mul_inv_cancel_left₀ (phase_ne _)] at k

theorem Represents.insert_mem (p : Represents P a) (h : P.IsUnitaryFlat) (r : Radial A)
    (hi : x ∈ P.U i) : insert P u i x w ∈ domain P A ↔ w ∈ A := by
  rw [p.mem u h r (z := insert P u i x w) (i := i) hi,coord_insert P u hi]

end ANNS.ChapterIII.FiberExpansion.Line
