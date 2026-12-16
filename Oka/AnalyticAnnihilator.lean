module

public import Oka.SteinIdeal
public import Oka.SolvedRelations

/-! Local equations from the annihilator of a section of a coherent module. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Remmert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein AnalyticSheaf Transfer
variable {X : Type} [TopologicalSpace X] {A : Functions X}
variable {E : Set X} {M : SheafOfModules.{0} A.R}



/-- A closed set is analytic as soon as its full vanishing ideal is of finite type. -/
theorem analytic_of_finite (hc : IsClosed E) (hf : (A.vanishingIdeal E).IsFiniteType) :
    AnalyticSubset A E := by
  intro p
  obtain ⟨V,hp,I,fi,g,hg⟩ := Thickening.generating hf p
  let e := Fintype.equivFin I
  refine ⟨V,hp,_,fun k => (g (e.symm k)).val,?_⟩
  intro x
  constructor
  · exact fun hx i => (show A.vanishes E (g (e.symm i)).val from
      (g (e.symm i)).property) x hx
  intro h
  have hz (i : I) : A.ev x (g i).val = 0 := by simpa using h (e i)
  by_contra hn
  let W := V ⊓ (⟨Eᶜ,hc.isOpen_compl⟩ : Opens X)
  let t : Sec (A.vanishingIdeal E) W :=
    ⟨(1 : Coeff A.R W),show A.vanishes E (1 : Coeff A.R W) from fun y hy => (y.property.2 hy).elim⟩
  obtain ⟨T,k,ht,hb⟩ := hg (W := W) inf_le_left t x ⟨x.property,hn⟩
  obtain ⟨b,he⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hb
  have he' := congrArg (fun z : Sec (A.vanishingIdeal E) T => z.val) he
  change (∑ i, b i • rst (A.vanishingIdeal E) (k.trans inf_le_left) (g i)).val = _ at he'
  rw [Submodule.coe_sum] at he'
  change (∑ i, b i * ρ A.R (k.trans inf_le_left) (g i).val) = ρ A.R k 1 at he'
  have he'' := congrArg (A.ev (⟨x.val,ht⟩ : T)) he'
  rw [map_sum,A.res,map_one] at he''
  apply zero_ne_one (α := ℂ)
  rw [← he'']
  symm
  apply Finset.sum_eq_zero
  intro i _
  rw [map_mul,A.res,hz i,mul_zero]

/-- No coherence assumption on the structure sheaf is needed here. -/
theorem finite_of_annihilator (hm : Coherent A.R M) (u : Sec M ⊤)
    (h : ∀ W (a : Coeff A.R W), a • rst M (le_top : W ≤ ⊤) u = 0 ↔ A.vanishes E a) :
    (A.vanishingIdeal E).IsFiniteType := by
  apply Thickening.finite_of
  intro p
  obtain ⟨V,i,hp,J,fj,g,hg,hs⟩ := solved M ⊤ hm (fun _ : Unit => u) p trivial
  let t (j : J) : Sec (A.vanishingIdeal E) V :=
    ⟨g j (), (h V _).mp (by simpa only [Equation,Fintype.sum_unique] using hg j)⟩
  refine ⟨V,hp,J,fj,t,?_⟩
  intro W k a x hx
  have ha : Equation M (fun _ : Unit => u) (k.trans i) (fun _ => a.val) := by
    simp only [Equation,Fintype.sum_unique]
    exact (h W _).mpr a.property
  obtain ⟨T,l,ht,b,hb⟩ := hs W k _ ha x hx
  refine ⟨T,l,ht,(Submodule.mem_span_range_iff_exists_fun _).mpr ⟨b,?_⟩⟩
  apply Subtype.ext
  change (∑ j, b j • rst (A.vanishingIdeal E) (l.trans k) (t j)).val = _
  rw [Submodule.coe_sum]
  exact hb ()


end Oka.Grauert.Remmert
