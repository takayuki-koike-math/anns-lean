module

public import Oka.AdicGenerators
public import Oka.ParameterTransition

/-! Quotients by pulled-back lists and their canonical maps for refinements and morphisms. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Adic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Horseshoe
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y} {V W U : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g)
variable {M N : SheafOfModules.{0} R} {L : SheafOfModules.{0} S}
open Cartan Parameter
variable {l m r : List (Coeff S ⊤)}
variable {z w t : Coeff S ⊤}


theorem Refines.cons (h : Refines l m) (e : z = t*w) : Refines (z::l) (w::m) := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl | ha
  · exact ⟨w,List.mem_cons_self,t,e⟩
  obtain ⟨y,hy,v,hv⟩ := h a ha
  exact ⟨y,List.mem_cons_of_mem _ hy,v,hv⟩

abbrev Q (M : SheafOfModules.{0} R) (l : List (Coeff S ⊤)) :=
  cut T M (l.map (pull u.σ ⊤))

abbrev out (M : SheafOfModules.{0} R) (l : List (Coeff S ⊤)) : M ⟶ Q u M l :=
  π T M _

theorem out_cons (M : SheafOfModules.{0} R) (z : Coeff S ⊤) (l : List (Coeff S ⊤)) :
    out u M (z::l) = proj u M z ≫ out u (fibre u M z) l := rfl

theorem annihilate (M : SheafOfModules.{0} R) (h : Refines l m) (hz : z ∈ l) :
    times T M (pull u.σ ⊤ z) ≫ out u M m = 0 := by
  obtain ⟨w,hw,t,rfl⟩ := h _ hz
  rw [map_mul,times_mul,Category.assoc]
  exact (congrArg (times T M (pull u.σ ⊤ t) ≫ ·)
    (π_kills T M (List.mem_map_of_mem (f := pull u.σ ⊤) hw))).trans comp_zero

theorem arrow_exists (a : M ⟶ N) (h : Refines l m) :
    ∃ b : Q u M l ⟶ Q u N m, out u M l ≫ b = a ≫ out u N m := by
  apply lift
  intro s hs
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hs
  rw [← Category.assoc,Parameter.natural,Category.assoc,annihilate u N h hz,comp_zero]

def arrow (a : M ⟶ N) (h : Refines l m) : Q u M l ⟶ Q u N m :=
  (arrow_exists u a h).choose

@[reassoc]
theorem out_arrow (a : M ⟶ N) (h : Refines l m) :
    out u M l ≫ arrow u a h = a ≫ out u N m :=
  (arrow_exists u a h).choose_spec

theorem arrow_id (M : SheafOfModules.{0} R) (h : Refines l l) :
    arrow u (𝟙 M) h = 𝟙 _ := by
  rw [← cancel_epi (out u M l),out_arrow,Category.id_comp,Category.comp_id]

theorem arrow_comp {P : SheafOfModules.{0} R} (a : M ⟶ N) (b : N ⟶ P)
    (h : Refines l m) (i : Refines m r) :
    arrow u a h ≫ arrow u b i = arrow u (a ≫ b) (h.trans i) := by
  rw [← cancel_epi (out u M l),out_arrow_assoc,out_arrow,out_arrow,Category.assoc]

theorem arrow_cons (a : M ⟶ N) (h : Refines l m) (e : z = t*w) :
    arrow u a (h.cons e) = arrow u (reduce T a (pull_factor u e)) h := by
  rw [← cancel_epi (out u M (z::l)),out_arrow,out_cons,out_cons,Category.assoc,out_arrow,
    proj,proj,π_reduce_assoc]

end Oka.Grauert.Adic
