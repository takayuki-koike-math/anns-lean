module

public import ANNS.ChapterI.FlatMonodromy

/-! # Naturality of monodromy and ANNS I.7.31(i) implies (ii)

The first result applies to every continuous map of coverings over the base.
For Cousin bundles, a G-valued change of fiber coordinates therefore conjugates
the actual group-valued monodromy. The converse classification and suspension
construction are not assumed here.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set unitInterval

namespace ANNS.CoveringNaturality

variable {E E' X : Type*} [TopologicalSpace E] [TopologicalSpace E'] [TopologicalSpace X]
    {p : E → X} {q : E' → X}

def fiberMap (f : C(E,E')) (hf : q ∘ f = p) (x : X) : p ⁻¹' {x} → q ⁻¹' {x} :=
  fun e ↦ ⟨f e,(congrFun hf e).trans e.property⟩

/-- A continuous map over the base commutes with actual endpoint transport. -/
theorem monodromy_natural (hp : IsCoveringMap p) (hq : IsCoveringMap q)
    (f : C(E,E')) (hf : q ∘ f = p) {x y : X}
    (a : Path.Homotopic.Quotient x y) (e : p ⁻¹' {x}) :
    hq.monodromy a (fiberMap f hf x e) = fiberMap f hf y (hp.monodromy a e) := by
  obtain ⟨γ⟩ := a
  let Γ := hp.liftPath γ e (γ.source.trans e.property.symm)
  have hΓ : p ∘ Γ = γ := hp.liftPath_lifts _ _ _
  have hΓ0 : Γ 0 = e := hp.liftPath_zero _ _ _
  have hqΓ : q ∘ (f.comp Γ) = γ := by
    funext t
    exact (congrFun hf (Γ t)).trans (congrFun hΓ t)
  apply Subtype.ext
  change (hq.monodromy (Path.Homotopic.Quotient.mk γ) (fiberMap f hf x e) : E') =
    f (hp.monodromy (Path.Homotopic.Quotient.mk γ) e)
  rw [hq.monodromy_eq_apply_one hqΓ (by change f (Γ 0) = f e; rw [hΓ0]),
    hp.monodromy_eq_apply_one hΓ hΓ0]
  rfl

end ANNS.CoveringNaturality

namespace ANNS.CousinData.Cocycle

variable {ι κ X G F : Type*} [TopologicalSpace X] [Group G] [TopologicalSpace G]
    [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F]
    [DiscreteTopology F] [FaithfulSMul G F]
    (c : Cocycle ι X G) (d : Cocycle κ X G)

/-- The necessary direction in I.7.31, under the local G-form of the bundle map. -/
theorem monodromy_conjugate_of_bundleMap
    (f : C(c.TotalSpace (F := F),d.TotalSpace (F := F)))
    (hf : d.projection ∘ f = c.projection) {x : X}
    (i : ι) (j : κ) (hi : x ∈ c.U i) (hj : x ∈ d.U j) (g : G)
    (hg : ∀ e : c.projection (F := F) ⁻¹' {x},
      d.fiberCoordinate j hj (ANNS.CoveringNaturality.fiberMap f hf x e) =
        g • c.fiberCoordinate i hi e)
    (a : FundamentalGroup X x) :
    d.monodromyRepresentation (F := F) j hj a =
      g * c.monodromyRepresentation (F := F) i hi a * g⁻¹ := by
  have hm : d.monodromyRepresentation (F := F) j hj a * g =
      g * c.monodromyRepresentation (F := F) i hi a := by
    apply eq_of_smul_eq_smul (α := F)
    intro v
    let e := (c.fiberCoordinate (F := F) i hi).symm v
    have hev : c.fiberCoordinate i hi e = v := (c.fiberCoordinate i hi).apply_symm_apply v
    have hn := congrArg (d.fiberCoordinate (F := F) j hj)
      (ANNS.CoveringNaturality.monodromy_natural c.isCoveringMap_projection
        d.isCoveringMap_projection f hf a.asHom e)
    rw [d.monodromyRepresentation_transport j hj a _,hg,hg,
      c.monodromyRepresentation_transport i hi a e,hev] at hn
    simpa only [mul_smul] using hn
  calc
    d.monodromyRepresentation (F := F) j hj a =
      (d.monodromyRepresentation (F := F) j hj a * g) * g⁻¹ := by simp
    _ = _ := congrArg (fun z ↦ z * g⁻¹) hm

end ANNS.CousinData.Cocycle
