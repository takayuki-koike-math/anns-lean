module

public import Oka.AnalyticSpaceLocal
public import Oka.NormalizeAtlas
public import Oka.NormalizePresentation
public import Oka.AnalyticStalkOpen

/-! Shrinking an arbitrary local ambient space to a second countable Hausdorff chart. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Normalize AnalyticGerm


namespace Infinitesimal
variable {X Y Z W : AnalyticSpace}
variable {U V : Type} [TopologicalSpace U] [TopologicalSpace V]
variable {A : Functions U} {B : Functions V}

theorem good_open (a : Atlas A) (x : U) :
    ∃ D : Opens U, x ∈ D ∧ T2Space D ∧ LocallyCompactSpace D ∧
      SecondCountableTopology D ∧ Atlas (onOpen A D) := by
  have h := SteinFactor.embeddings_of_cover (A := A) (fun y => by
    obtain ⟨V,_,hy,l⟩ := a y ⊤ trivial
    exact ⟨V,hy,l⟩)
  obtain ⟨D,hx,n,j,p⟩ := h x
  let _ : Nonempty D := ⟨⟨x,hx⟩⟩
  let _ : LocallyCompactSpace (Set.range j) :=
    (Stein.locallyClosed (by rintro _ ⟨y,rfl⟩; exact p.analytic y)).locallyCompactSpace
  let _ : LocallyCompactSpace D := p.embedding.toHomeomorph.isOpenEmbedding.locallyCompactSpace
  refine ⟨D,hx,p.embedding.t2Space,inferInstance,p.embedding.secondCountableTopology,?_⟩
  obtain ⟨k,hk⟩ := Function.Injective.hasLeftInverse p.embedding.injective
  exact Normalize.atlas_iff.mpr fun v =>
    (show Normalize.Model (onOpen A D) (Set.range j) j k v from
      Eventually.of_forall (Normalize.param_of_presentation p hk)).embedded

theorem open_scalar (a : Atlas A) (D : Opens U) (b : Atlas (onOpen A D)) (p : D) (z : ℂ) :
    fromOpen A.R D p (scalar b p z) = scalar a p.val z := by
  have h : b.scalars z =
      ρ A.R (Open.up_le D) (ρ A.R le_top (a.scalars z)) := by
    apply (onOpen A D).ext
    intro y
    rw [b.ev_scalars]
    change _ = A.ev ⟨y.val.val,(Open.up_mem D y.val).mpr y.property⟩ _
    rw [A.res,A.res,a.ev_scalars]
  change fromOpen A.R D p (global (Open.ring D A.R) p (b.scalars z)) = _
  rw [h,fromOpen_global]
  exact StalkRing.restrict _ _ _ _
end Infinitesimal
end Oka.Grauert.AnalyticSpace
