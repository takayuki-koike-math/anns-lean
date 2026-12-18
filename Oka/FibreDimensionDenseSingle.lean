module

public import Oka.FibreDimensionDenseFinite

/-! Purity and irreducibility are both reflected if single-point fibres are dense upstairs. -/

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
  (g : closure (E ∩ f.base ⁻¹' D) = E) (s : ∀ y ∈ D, (E ∩ Fiber f.base y).Subsingleton)

include a h g s

theorem dense_pure_iff (n : ℕ) : PureDim Y.A (f.base '' E) n ↔ PureDim X.A E n := by
  have r : ∀ y ∈ D, (E ∩ Fiber f.base y).Finite := fun y hy => (s y hy).finite
  refine ⟨fun v x hx => le_antisymm ((dense_bound a h g r _).mp v.bounded x hx) ?_,
    dense_pure a h g r⟩
  have i : E ∩ f.base ⁻¹' D ⊆ locus X.A E n := by
    rintro z ⟨hz,w⟩
    have k := mem_image_of_mem f.base hz
    obtain ⟨t,l,e⟩ := (dense_max a h g r k).1
    have eq : t = z := s (f.base z) w l ⟨hz,rfl⟩
    exact ⟨hz,((eq ▸ e : localDim X.A E z = localDim Y.A (f.base '' E) (f.base z)).trans
      (v _ k)).symm.le⟩
  have p := closure_minimal i (locus_analytic X.atlas a (WithBot.bot_lt_coe _)).closed
  rw [g] at p
  exact (p hx).2

omit a h in
theorem covers_dense (t : IsClosed F) (i : f.base '' E ⊆ f.base '' (E ∩ F)) :
    E ⊆ F := by
  have k : E ∩ f.base ⁻¹' D ⊆ F := by
    rintro x ⟨hx,v⟩
    obtain ⟨z,hz,w⟩ := i (mem_image_of_mem f.base hx)
    have e : z = x := s _ v ⟨hz.1,w⟩ ⟨hx,rfl⟩
    exact e ▸ hz.2
  exact g.symm.subset.trans (closure_minimal k t)

theorem dense_irreducible : Irreducible Y.A (f.base '' E) ↔ Irreducible X.A E := by
  refine ⟨fun r => ⟨r.1.of_image,?_⟩,Components.image_irreducible f.hol⟩
  intro F L b c i
  have u (Z : Set X) (z : AnalyticSubset X.A Z) :
      AnalyticSubset Y.A (f.base '' (E ∩ Z)) :=
    remmert_on_subset f.hol X.atlas Y.atlas (AnalyticSets.inter a z)
      (proper_subset h (a.closed.inter z.closed) inter_subset_left)
  refine (r.2 _ _ (u F b) (u L c) ?_).imp (covers_dense g s b.closed) (covers_dense g s c.closed)
  rintro _ ⟨x,hx,rfl⟩
  exact (i hx).imp (fun w => ⟨x,⟨hx,w⟩,rfl⟩) (fun w => ⟨x,⟨hx,w⟩,rfl⟩)
end Oka.Grauert.AnalyticSpace.FibreDimension
