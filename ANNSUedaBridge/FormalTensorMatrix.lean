module

public import ANNSUedaBridge.FormalTensorSolve

/-! # ANNS IV.2.19. Local matrix membership and Cartan lifting without global surjectivity -/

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

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open scoped Classical
namespace FormalPrinciple.Change

variable {R : LocRingSpC} {J D : DefiningIdeal R} {C : Set R.space} {U V : Opens C}
    {x : R.space} {m n : ℕ} {A B : Opens R.space} {p : J.base}

open ModuleTower
namespace FormalSpace.Completed
open JetStage

variable {M N P : Sh R} {L : Type}

namespace Division
open Oka.Grauert Oka.Stein
variable {I K T : Type} [Fintype I] [Fintype K] [Fintype T]

abbrev Fun (R : LocRingSpC) (B : Opens R.space) := ↥(Sections R.space B)
abbrev coord (b : x ∈ B) (z : I → Fun R B) (i : I) := germAt R b (z i)
abbrev cols (b : x ∈ B) (r : K → I → Fun R B) (k : K) := coord b (r k)
abbrev linMap {A : Type} [CommRing A] {E : Type} [AddCommGroup E] [Module A E] (s : I → E)
    : (I → A) →ₗ[A] E := Fintype.linearCombination A s

theorem linear_apply {A : Type} [CommRing A] {E : Type} [AddCommGroup E] [Module A E]
    (s : I → E) (v : I → A) : linMap s v = ∑ i, v i • s i := rfl

omit [Fintype I] in
theorem coord_sum (b : x ∈ B) (s : K → I → Fun R B) (v : K → Fun R B) :
    coord b (linMap s v) = linMap (cols b s) (coord b v) := by
  funext i
  simp only [linear_apply,coord,cols,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,map_sum,map_mul]

theorem local_coordinates (b : x ∈ B) (s : I → Fun R B) (t : K → I → Fun R B)
    (e : coord b s ∈ Submodule.span (LocalRing R x) (Set.range (cols b t))) :
    ∃ (V : Opens R.space) (i : V ≤ B), x ∈ V ∧ ∃ a : K → Fun R V, ∀ j,
      (∑ k, a k * R.space.presheaf.map (homOfLE i).op (t k j)) =
        R.space.presheaf.map (homOfLE i).op (s j) := by
  obtain ⟨z,hz⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp e
  obtain ⟨W,w,l,a,d⟩ := coefficient_representatives (R:=ComplexGeometry.structureSheaf R)
    b (fun k => forgetStalk R x (z k))
  let A := ComplexGeometry.structureSheaf R
  let y (j : I) : Coherence.Coeff A W := ∑ k, a k * Oka.Transfer.ρ A w (t k j)
  have q (j : I) : germR A l (y j) = germR A l (Oka.Transfer.ρ A w (s j)) := by
    unfold y
    rw [map_sum,germR_res]
    have r := congrArg (forgetStalk R x) (congrFun hz j)
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,cols,coord,map_sum,map_mul] at r
    refine Eq.trans ?_ (r.trans (forgetStalk_germ b (s j)))
    apply Finset.sum_congr rfl
    intro k _
    rw [map_mul,d,germR_res]
    exact congrArg _ (forgetStalk_germ b (t k j)).symm
  obtain ⟨V,i,v,f⟩ := finite_germ_equalities l y _ q
  refine ⟨V,i.trans w,v,fun k => Oka.Transfer.ρ A i (a k),?_⟩
  intro j
  have w := f j
  simp only [y,map_sum,map_mul,Oka.Transfer.rr] at w
  exact w

theorem matrix_solve (h : IsComplexSpace R) (u : SteinOpen (ThickModel.functions h) B)
    (s : I → Fun R B) (t : K → I → Fun R B)
    (e : ∀ x (b : x ∈ B), coord b s ∈ Submodule.span (LocalRing R x) (Set.range (cols b t))) :
    s ∈ Submodule.span (Fun R B) (Set.range t) := by
  let F := Presentation.tuples (ComplexGeometry.structureSheaf R) I
  have hm : Coherent F := (coherent_iff_oka _).mpr
    (Presentation.tuples_coherent ((coherent_iff_oka _).mp h.coherent))
  have g : LocalExpression (M:=F) (B:=B) t s := by
    intro x b
    obtain ⟨V,i,v,a,d⟩ := local_coordinates b s t (e x b)
    refine ⟨V,i,v,a,?_⟩
    change (∑ k, a k • (fun j => R.space.presheaf.map (homOfLE i).op (t k j))) =
      (fun j => R.space.presheaf.map (homOfLE i).op (s j))
    funext j
    rw [Finset.sum_apply]
    exact d j
  obtain ⟨a,r⟩ := solve h u hm g
  exact (Submodule.mem_span_range_iff_exists_fun _).mpr ⟨a,r⟩

end Division

end FormalSpace.Completed
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
