module

public import Oka.FibreDimensionFiniteSurjection
public import Oka.AnalyticDimensionDenseComparison

/-! Maximum formula and exact dimension strata even on exceptional fibres of a generically finite map. -/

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

variable (a : AnalyticSubset X.A E) (h : IsProperMap (fun x : E => f.base x.val))
  (g : closure (E ∩ f.base ⁻¹' D) = E) (v : ∀ y ∈ D, (E ∩ Fiber f.base y).Finite)
include a h g v

theorem dense_le (hx : x ∈ E) :
    localDim X.A E x ≤ localDim Y.A (f.base '' E) (f.base x) :=
  dense_comparison X.atlas Y.atlas a (remmert_on_subset f.hol X.atlas Y.atlas a h)
    (mapsTo_image f.base E) g (fun _ hz => local_le_at_finite a h (v _ hz.2) hz.1 rfl) hx

theorem dense_max (hy : y ∈ f.base '' E) :
    IsGreatest (localDim X.A E '' (E ∩ Fiber f.base y)) (localDim Y.A (f.base '' E) y) := by
  obtain ⟨x,hx,e,l⟩ := local_image_realized a h hy
  subst y
  refine ⟨⟨x,⟨hx,rfl⟩,le_antisymm (dense_le a h g v hx) l⟩,?_⟩
  rintro _ ⟨z,⟨hz,t⟩,rfl⟩
  rw [← show f.base z = f.base x from t]
  exact dense_le a h g v hz

theorem dense_strata (d : WithBot ℕ∞) :
    locus Y.A (f.base '' E) d = f.base '' locus X.A E d := by
  ext y
  constructor
  · rintro ⟨hy,l⟩
    obtain ⟨x,hx,e,t⟩ := local_image_realized a h hy
    exact ⟨x,⟨hx,l.trans t⟩,e⟩
  rintro ⟨x,⟨hx,t⟩,rfl⟩
  exact ⟨mem_image_of_mem f.base hx,t.trans (dense_le a h g v hx)⟩

theorem dense_bound (n : ℕ) :
    Bounded Y.A (f.base '' E) n ↔ Bounded X.A E n :=
  ⟨fun l _ hx => (dense_le a h g v hx).trans (l _ (mem_image_of_mem f.base hx)),
    image_bound a h⟩

theorem dense_pure (u : PureDim X.A E n) : PureDim Y.A (f.base '' E) n := by
  intro y hy
  obtain ⟨x,w,k⟩ := (dense_max a h g v hy).1
  exact k.symm.trans (u x w.1)
end Oka.Grauert.AnalyticSpace.FibreDimension
