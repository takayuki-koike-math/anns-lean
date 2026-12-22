module

public import ANNS.ChapterIII.BumpChain

/-! # ANNS III.2.158. Geometric bumping from a strictly plurisubharmonic defining germ -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1360000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Bumping.Support

open Set Filter ComplexTangent Plurisubharmonic
open scoped Topology ContDiff
open ANNS.Convexity Jet Strict
variable {n : ℕ} {x y z : H n} {f g : H n → ℝ} {D : Set (H n)}
open Oka.Stein Oka.Grauert Oka.Transfer
open ComplexGeometry Plurisubharmonic.Space Metric
variable {X : Type} [TopologicalSpace X] {A : Functions X} {U W : Opens X}
variable {v : X → ℝ} {p : X}
variable {V Q : Opens X} {w : X → ℝ} {ι : Type} {P : ι → Site A}
variable {D₀ : (X → ℝ) → Prop}

structure Prepared (P : ι → Site A) (v : X → ℝ) (U W : Opens X) : Prop where
  valid : Valid P v U
  small : ∀ i, (P i).outer ⊆ W
  cover : ∀ x ∈ frontier (U : Set X), ∃ i, 0 < (P i).bump x

namespace Prepared

theorem select [T2Space X] (d : Coordinates A)
    (k : IsCompact (closure (U : Set X))) (C : Site A → Prop)
    (a : ∀ x ∈ frontier (U : Set X), ∃ s : Site A, s.Good v ∧ s.Describes v U ∧
      s.outer ⊆ W ∧ s.bump x = 1 ∧ C s) :
    ∃ (J : Type) (_ : Finite J) (P : J → Site A), Prepared P v U W ∧ ∀ j, C (P j) := by
  let F := frontier (U : Set X)
  have z : IsCompact F := k.of_isClosed_subset isClosed_frontier frontier_subset_closure
  choose S g e b t f using fun x : F => a x x.property
  obtain ⟨s,h⟩ := z.elim_finite_subcover (fun x => {y | 0 < (S x).bump y})
    (fun x => isOpen_lt continuous_const ((S x).b.continuous d))
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,show 0 < (S ⟨x,hx⟩).bump x by
      rw [show (S ⟨x,hx⟩).bump x = 1 from t ⟨x,hx⟩]; exact zero_lt_one⟩)
  refine ⟨↥s,inferInstance,fun j => S j.val,
    ⟨⟨fun j => g j.val,fun j => e j.val⟩,fun j => b j.val,?_⟩,fun j => f j.val⟩
  intro x hx
  obtain ⟨i,hi,u⟩ := mem_iUnion₂.mp (h hx)
  exact ⟨⟨i,hi⟩,u⟩

theorem locallyStein (a : Prepared P v U W) : LocallyStein A U := by
  intro x hx
  obtain ⟨i,t⟩ := a.cover x hx
  refine ⟨(P i).dom,(P i).b.localized x t.ne',?_⟩
  rw [inf_comm]
  exact (P i).stein (a.valid.good i) (a.valid.desc i)

theorem chain [T2Space X] [Finite ι] (a : Prepared P v U W)
    (d : Coordinates A) (l : Defines A v U)
    (r : StableUnder P D₀) (e : D₀ v) :
    ∃ (w : X → ℝ) (V : Opens X), ChainOf P D₀ U w V ∧ closure (U : Set X) ⊆ V := by
  let _ := Fintype.ofFinite ι
  obtain ⟨w,V,h,_,c⟩ := ChainOf.construct d a.valid r e Finset.univ
  refine ⟨w,V,h,?_⟩
  intro x hx
  by_cases i : x ∈ U
  · exact h.bumped.le i
  have f : x ∈ frontier (U : Set X) := ⟨hx,fun j => i (interior_subset j)⟩
  obtain ⟨j,t⟩ := a.cover x f
  exact (h.valid.desc j x ((P j).b.localized x t.ne')).mpr
    ((c j (Finset.mem_univ j) _ t).trans_eq (l _ f).1)

end Prepared

/-- Cohomological consequences of geometric bumping, with the enlargement
    inside any prescribed open neighbourhood of the closure. -/
def Bumpable (A : Functions X) (U : Opens X) : Prop :=
  LocallyStein A U ∧ ∀ W : Opens X, closure (U : Set X) ⊆ W →
    ∃ V : Opens X, Bumped A U V ∧ closure (U : Set X) ⊆ V ∧
      IsCompact (closure (V : Set X)) ∧ closure (V : Set X) ⊆ W

theorem Defines.sites [T2Space X] (l : Defines A v U) (d : Coordinates A)
    (k : IsCompact (closure (U : Set X))) (i : closure (U : Set X) ⊆ W) :
    ∃ (J : Type) (_ : Finite J) (P : J → Site A), Prepared P v U W := by
  obtain ⟨J,t,B,z,_⟩ := Prepared.select (v := v) (W := W) d k (fun _ => True) (by
    intro x hx
    obtain ⟨s,g,r,b,e⟩ := Site.prepare d l x hx (i (frontier_subset_closure hx))
    exact ⟨s,g,r,b,e,trivial⟩)
  exact ⟨J,t,B,z⟩

theorem Defines.bumpable [T2Space X] (l : Defines A v U) (d : Coordinates A)
    (k : IsCompact (closure (U : Set X))) : Bumpable A U := by
  constructor
  · obtain ⟨_,_,_,a⟩ := l.sites d k (W := ⊤) (subset_univ _)
    exact a.locallyStein
  intro W i
  obtain ⟨J,t,B,a⟩ := l.sites d k i
  obtain ⟨w,V,h,c⟩ := a.chain d l (D₀ := fun _ => True)
    (fun _ _ _ => Eventually.of_forall fun _ => trivial) trivial
  exact ⟨V,h.bumped,c,h.bounded k i a.small⟩

end ANNS.ChapterIII.Bumping.Support
