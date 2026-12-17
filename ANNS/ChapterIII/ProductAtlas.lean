module

public import ANNS.ChapterIII.ProductCharts
public import ANNS.ChapterIII.ManifoldDimension

/-! # ANNS III.2.3(iv). Binary product of complex manifolds and its universal property -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace Atlas

variable {A : Atlas X} {B : Atlas Y} {C : Atlas Z} {F : X → Y} {G : Y → Z}
    {x : X} {f g : X → ℂ}

def prod (A : Atlas X) (B : Atlas Y) : Atlas (X × Y) where
  chart z := (A.chart z.1).prod (B.chart z.2)
  mem _ := Chart.mem_prod.mpr ⟨A.mem _,B.mem _⟩
  transition p q _ h h' :=
    Chart.product_change (A.transition p.1 q.1 h.1 h'.1)
      (B.transition p.2 q.2 h.2 h'.2) h.1 h.2

theorem RegularAt.pair {g : X → Z} (h : A.RegularAt B F x) (k : A.RegularAt C g x) :
    A.RegularAt (B.prod C) (fun z ↦ (F z,g z)) x := Chart.RegularAt.pair h k

theorem fst (A : Atlas X) (B : Atlas Y) : (A.prod B).Regular A Prod.fst :=
  fun z ↦ Chart.fst (A.mem z.1) (B.chart z.2)

theorem snd (A : Atlas X) (B : Atlas Y) : (A.prod B).Regular B Prod.snd :=
  fun z ↦ Chart.snd (B.mem z.2) (A.chart z.1)

theorem prod_iff {f : X → Y × Z} :
    A.RegularAt (B.prod C) f x ↔ A.RegularAt B (Prod.fst ∘ f) x ∧ A.RegularAt C (Prod.snd ∘ f) x :=
  ⟨fun h ↦ ⟨(fst B C (f x)).comp h,(snd B C (f x)).comp h⟩, fun h ↦ h.1.pair h.2⟩

theorem prod_pure (hA : A.Pure n) (hB : B.Pure m) : (A.prod B).Pure (n+m) :=
  fun z ↦ congrArg₂ Nat.add (hA z.1) (hB z.2)

theorem example_2_3_product [T2Space X] [T2Space Y] [SecondCountableTopology X]
    [SecondCountableTopology Y] (hA : A.Pure n) (hB : B.Pure m) :
    IsComplexManifold (A.prod B).object ∧ PureDim (A.prod B).object (n+m) :=
  ⟨(A.prod B).manifold,(pure_iff _).mpr (prod_pure hA hB)⟩

end Atlas

end ANNS.ChapterIII.ComplexGeometry
