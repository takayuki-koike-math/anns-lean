module

public import Oka.FibreDimensionLocalRealization

/-! Over even one finite fibre, the local dimension of the image is the maximum of the local dimensions above it. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.FibreDimension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf AnalyticSpace StalkRing RegularSequence AnalyticDimension AnalyticSets
variable {X Y Z : AnalyticSpace} {I J : Type} [Fintype I] [Fintype J]
variable {W : AnalyticSpace} {x : X} {y : Y} {z : Z} {w : W}
variable {k n d m : ℕ} {P Q : ClosedIdeal X} {f : X ⟶ Y}
variable {E F L : Set X} {D : Set Y} {q : ℕ}

theorem local_le_at_finite (a : AnalyticSubset X.A E)
    (h : IsProperMap (fun x : E => f.base x.val))
    (v : (E ∩ Fiber f.base y).Finite) (hx : x ∈ E) (e : f.base x = y) :
    localDim X.A E x ≤ localDim Y.A (f.base '' E) y := by
  subst y
  have b := (not_jumpOn f a _ 0).mp ((finite_over_iff a h _).mp v)
  have l := AnalyticDimension.dimension_le X.atlas Y.atlas f.hol a
    (remmert_on_subset f.hol X.atlas Y.atlas a h) hx (mapsTo_image f.base E)
  refine l.trans ?_
  have t := b x ⟨hx,rfl⟩
  rw [Nat.cast_zero] at t
  simpa only [add_zero] using add_le_add_right t (localDim Y.A (f.base '' E) (f.base x))

theorem local_max (a : AnalyticSubset X.A E)
    (h : IsProperMap (fun x : E => f.base x.val)) (hy : y ∈ f.base '' E)
    (v : (E ∩ Fiber f.base y).Finite) :
    IsGreatest (localDim X.A E '' (E ∩ Fiber f.base y)) (localDim Y.A (f.base '' E) y) := by
  obtain ⟨x,hx,e,l⟩ := local_image_realized a h hy
  refine ⟨⟨x,⟨hx,e⟩,le_antisymm (local_le_at_finite a h v hx e) l⟩,?_⟩
  rintro _ ⟨z,⟨hz,t⟩,rfl⟩
  exact local_le_at_finite a h v hz t

theorem finite_locus (a : AnalyticSubset X.A E)
    (h : IsProperMap (fun x : E => f.base x.val))
    (b : ∀ y ∈ f.base '' E, (E ∩ Fiber f.base y).Finite) (d : WithBot ℕ∞) :
    locus Y.A (f.base '' E) d = f.base '' locus X.A E d := by
  ext y
  constructor
  · rintro ⟨hy,l⟩
    obtain ⟨x,hx,e,t⟩ := local_image_realized a h hy
    exact ⟨x,⟨hx,l.trans t⟩,e⟩
  rintro ⟨x,⟨hx,t⟩,rfl⟩
  have w := mem_image_of_mem f.base hx
  exact ⟨w,t.trans (local_le_at_finite a h (b _ w) hx rfl)⟩

theorem finite_pure (a : AnalyticSubset X.A E)
    (h : IsProperMap (fun x : E => f.base x.val))
    (b : ∀ y ∈ f.base '' E, (E ∩ Fiber f.base y).Finite)
    (u : PureDim X.A E n) : PureDim Y.A (f.base '' E) n := by
  intro y hy
  obtain ⟨x,w,k⟩ := (local_max a h hy (b y hy)).1
  exact k.symm.trans (u x w.1)
end Oka.Grauert.AnalyticSpace.FibreDimension
