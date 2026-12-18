module

public import Oka.RegularParameters

/-! Lifting modulo any ideal of parameters in the maximal ideal suffices for stalk surjectivity. The use of Nakayama is on the coherent cokernel. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.RegularSequence
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Parameter ComplexStalk Adic
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable {L K N : SheafOfModules.{0} S} {l : List (Coeff S ⊤)}

theorem onto_modulo (e : K ⟶ L) (b : Atlas B) (hk : K.IsFiniteType)
    (hl : Coherent S L) (hv : Vanishes D l p)
    (h : ∀ x : G c L p, ∃ y, x - morph c p e y ∈ multiples D c p L l) :
    Function.Surjective (morph c p e) := by
  let d := cokernel.π e
  have z (w : G c (cokernel e) p) : w ∈ multiples D c p (cokernel e) l := by
    obtain ⟨x,rfl⟩ := ComplexStalk.onto c p d w
    obtain ⟨y,hy⟩ := h x
    have m := morph_mem D c p d hy
    rw [map_sub,ComplexStalk.zero_morph c (cokernel.condition e) y,sub_zero] at m
    exact m
  have t : Subsingleton (residue D c p (cokernel e) l) := by
    have k (x : residue D c p (cokernel e) l) : x = 0 := by
      obtain ⟨v,rfl⟩ := Submodule.Quotient.mk_surjective _ x
      exact (Submodule.Quotient.mk_eq_zero _).mpr (z v)
    exact ⟨fun x y => (k x).trans (k y).symm⟩
  have f := Principal.off_stalk c p
    ((residue_detects D c p b (cokernel_coherent e hk hl) hv).mp t)
  intro x
  exact (ComplexStalk.exact c p (ShortComplex.exact_cokernel e) x).mp (f.elim _ _)

theorem preimage_multiples (e : K ⟶ L) (h : Function.Surjective (morph c p e))
    {x : G c L p} (k : x ∈ multiples D c p L l) :
    ∃ y ∈ multiples D c p K l, morph c p e y = x := by
  have i : (morph c p (𝟙 L)).range ≤ (morph c p e).range := by
    rw [LinearMap.range_eq_top.mpr h]
    exact le_top
  obtain ⟨y,hy,d⟩ := lift_multiples D c p _ _ i k
  exact ⟨y,hy,d.trans (ComplexStalk.id c x)⟩
end Oka.Grauert.RegularSequence
