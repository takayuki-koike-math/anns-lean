module

public import ANNSUedaBridge.FormalTensorFree
public import ANNSUedaBridge.FormalTensorRelations

/-! # ANNS IV.2.19. Choosing generators of all powers on a common open and multiplying matrices -/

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

open scoped Pointwise

/-- The ideal admits a tuple generating every stalk on B. -/
def Framed (J : DefiningIdeal R) (B : Opens R.space) : Prop :=
  ∃ (r : ℕ) (f : Fin r → Fun R B), ∀ y (b : y ∈ B), J.atPoint y = generatedAt (R:=R) f b

theorem Framed.cut (e : Framed J B) (j : A ≤ B) : Framed J A := by
  obtain ⟨r,f,a⟩ := e
  refine ⟨r,shrinkTuple (R:=R) j f,?_⟩
  intro y b
  rw [generatedAt_shrink]
  exact a y (j b)

theorem Framed.good (e : Framed J B) (h : IsComplexSpace R) (hj : J.IsCoherent)
    (u : SteinOpen (ThickModel.functions h) B) : OpenTower.Good J B := by
  obtain ⟨r,f,a⟩ := e
  exact OpenTower.good_of_stein h hj u f a

theorem Framed.powers (e : Framed J B) (n : ℕ) :
    ∃ (r : ℕ) (f : Fin r → Fun R B),
      (∀ y (b : y ∈ B), J.atPoint y ^ (n+1) = Ideal.span (Set.range (coord b f))) ∧
      J.onOpen B ^ (n+1) ≥ Ideal.span (Set.range f) := by
  obtain ⟨r,t,a⟩ := e
  obtain ⟨k,f,c⟩ := OpenTower.tuple_power (R:=R) t (n+1)
  refine ⟨k,f,?_,?_⟩
  · intro y b
    rw [a y b,generators_power,← c,← Set.range_comp]
    rfl
  · rw [c,OpenTower.power_span]
    apply Ideal.pow_right_mono
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact (J.onOpen_iff _).mpr fun y =>
      (a y.val y.property).ge (Ideal.subset_span (mem_range_self i))

abbrev grid (f : T → Fun R B) (r : K → I → Fun R B) (l : T × K) : I → Fun R B :=
  f l.1 • r l.2

omit [Fintype I] [Fintype K] [Fintype T] in
theorem grid_span (b : x ∈ B) (f : T → Fun R B) (r : K → I → Fun R B) :
    Submodule.span (LocalRing R x) (Set.range (cols b (grid f r))) =
      Ideal.span (Set.range (coord b f)) •
        Submodule.span (LocalRing R x) (Set.range (cols b r)) := by
  rw [Powers.products]
  apply congrArg (Submodule.span _)
  apply congrArg Set.range
  funext l j
  exact map_mul (germAt R b) (f l.1) (r l.2 j)

omit [Fintype I] in
theorem coord_basis (b : x ∈ B) :
    cols b (unitCols (Fun R B) I) = unitCols (LocalRing R x) I := by
  funext i j
  by_cases e : j = i
  · subst j
    simp [cols,coord,unitCols]
  · simp [cols,coord,unitCols,Pi.single_eq_of_ne e]

theorem Framed.free (e : Framed J B) (I : Type) [Fintype I] (n : ℕ) :
    ∃ (T : Type) (_ : Fintype T) (s : T → I → Fun R B),
      (∀ x (b : x ∈ B), part (J.atPoint x) (I → LocalRing R x) n =
        Submodule.span (LocalRing R x) (Set.range (cols b s))) ∧
      Submodule.span (Fun R B) (Set.range s) ≤ part (J.onOpen B) (I → Fun R B) n := by
  obtain ⟨r,f,u,v⟩ := e.powers n
  refine ⟨Fin r × I,inferInstance,grid f (unitCols (Fun R B) I),?_,?_⟩
  · intro y b
    rw [grid_span,coord_basis,basis_span,part,u y b]
  · change Submodule.span _ (Set.range fun z : Fin r × I => f z.1 • unitCols (Fun R B) I z.2) ≤ _
    rw [← Powers.products,basis_span]
    exact Submodule.smul_mono_left v

end Division

end FormalSpace.Completed
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
