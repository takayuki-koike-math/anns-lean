module

public import Oka.PrincipalPartsGeneric

/-! On a neighbourhood of a compact set, the order and equality of any two full numerical functions are decided by a fixed number of terms. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.PrincipalParts
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 95000
open Transfer Stein AnalyticSheaf AnalyticSpace StalkRing ComplexStalk RegularSequence BaseChange FibreDimension
variable {W X Y Z U V : AnalyticSpace}
variable {f : X ⟶ Y} {p q : W ⟶ X} {s : X ⟶ W}
variable {j : U ⟶ W} {g : U ⟶ pt} {a : U ⟶ X} {x : X} {y : Y} {z : U}
variable {M L : SheafOfModules.{0} X.R} {N : SheafOfModules.{0} W.R}
variable {n d k : ℕ}
variable {H : X → ℕ → ℕ} {K E : Set X}

theorem Profile.compare (a : Profile (X := X) H) (c : IsCompact K) :
    ∃ (n : ℕ) (V : Opens X), K ⊆ V ∧
      ∀ x ∈ V, ∀ y ∈ V, H x ≤ H y ↔ ∀ k ≤ n, H x k ≤ H y k := by
  obtain ⟨L,l,i⟩ := exists_compact_superset c
  obtain ⟨d,t⟩ := dimension_compact l
  choose r e using universal_test d
  have f := a.finite l
  refine ⟨f.toFinset.sup r,⟨_,isOpen_interior⟩,i,fun x hx y hy => ⟨fun g k _ => g k,?_⟩⟩
  intro g
  have u : H y ∈ f.toFinset := f.mem_toFinset.mpr ⟨y,interior_subset hy,rfl⟩
  exact (e (H y) X H a x (t x (interior_subset hx))).mpr fun k p =>
    g k (p.trans (Finset.le_sup u))

theorem Profile.determine (a : Profile (X := X) H) (c : IsCompact K) :
    ∃ (n : ℕ) (V : Opens X), K ⊆ V ∧
      ∀ x ∈ V, ∀ y ∈ V, H x = H y ↔ ∀ k ≤ n, H x k = H y k := by
  obtain ⟨n,V,i,t⟩ := a.compare c
  refine ⟨n,V,i,fun x hx y hy => ⟨fun e k _ => congrFun e k,?_⟩⟩
  intro e
  exact le_antisymm ((t x hx y hy).mpr (fun k l => (e k l).le))
    ((t y hy x hx).mpr (fun k l => (e k l).ge))
end Oka.Grauert.AnalyticSpace.PrincipalParts
