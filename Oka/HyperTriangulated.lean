module

public import Oka.HyperCohomological

/-! Stability under distinguished triangles of bounded-below complexes and the resulting triangulated object property. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex Pretriangulated Triangulated Oka.Grauert.Horseshoe
open scoped Classical
namespace Oka.Grauert.Hyper
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 128000
universe v u w
variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
variable {P : C → Prop} (s : Stable P)

include s

omit [HasDerivedCategory.{w} C] in
theorem Stable.five {A B D E G : C} {a : A ⟶ B} {b : B ⟶ D} {c : D ⟶ E} {d : E ⟶ G}
    (i : ExactPair a b) (j : ExactPair b c) (k : ExactPair c d)
    (x : P A) (y : P B) (z : P E) (t : P G) : P D :=
  s.extension _ (ExactPair.shortExact i j k) (s.cokernel a x y) (s.kernel d z t)

theorem Stable.middle (T : Triangle (DerivedCategory.Plus C)) (hT : T ∈ distTriang _)
    (x : onCohomology P T.obj₁) (y : onCohomology P T.obj₃) : onCohomology P T.obj₂ := by
  intro n
  let H := DerivedCategory.Plus.homologyFunctor C 0
  let a := H.homologySequenceδ T (n-1) n (by omega)
  let d := H.homologySequenceδ T n (n+1) rfl
  have i : ExactPair a ((H.shift n).map T.mor₁) :=
    ⟨H.homologySequenceδ_comp T hT _ _ _,H.homologySequence_exact₁ T hT _ _ _⟩
  have j : ExactPair ((H.shift n).map T.mor₁) ((H.shift n).map T.mor₂) :=
    ⟨by rw [← Functor.map_comp,comp_distTriang_mor_zero₁₂ _ hT,Functor.map_zero],
      H.homologySequence_exact₂ T hT n⟩
  have k : ExactPair ((H.shift n).map T.mor₂) d :=
    ⟨H.comp_homologySequenceδ T hT _ _ _,H.homologySequence_exact₃ T hT _ _ _⟩
  exact s.five i j k (y (n-1)) (x n) (y n) (x (n+1))

theorem Stable.triangulated : (onCohomology P).IsTriangulated :=
  let _ := s.isoClosed
  let _ := s.shiftClosed
  let _ := s.containsZero
  let _ : (onCohomology P).IsTriangulatedClosed₂ :=
    ObjectProperty.IsTriangulatedClosed₂.mk' s.middle
  .mk

theorem Stable.cone (T : Triangle (DerivedCategory.Plus C)) (hT : T ∈ distTriang _)
    (x : onCohomology P T.obj₁) (y : onCohomology P T.obj₂) : onCohomology P T.obj₃ :=
  let _ := s.isoClosed
  let _ := s.triangulated
  (onCohomology P).ext_of_isTriangulatedClosed₃ T hT x y
end Oka.Grauert.Hyper
