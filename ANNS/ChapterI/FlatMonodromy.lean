module

public import ANNS.ChapterI.FlatTransport
public import ANNS.ChapterI.DiscreteCousin
public import ANNS.ChapterI.FundamentalGroups
public import Mathlib.Algebra.Group.End

/-! # The monodromy representation, ANNS I.7.30

The representation is extracted from the actual covering monodromy, after
proving that it acts by one group element on the whole fiber. The source
uses mathlib's composition convention, i.e. the opposite of ANNS's Pi1.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Bundle

namespace ANNS.CousinData.Cocycle

variable {ι X G F : Type*} [TopologicalSpace X] [Group G] [TopologicalSpace G]
    [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F] (c : Cocycle ι X G)

def fiberCoordinate {x : X} (i : ι) (hx : x ∈ c.U i) :
    (c.projection (F := F) ⁻¹' {x}) ≃ F where
  toFun e := (c.localTrivialization (F := F) i e.val).2
  invFun v := ⟨(c.localTrivialization (F := F) i).toOpenPartialHomeomorph.symm (x,v),
    (c.localTrivialization (F := F) i).proj_symm_apply' hx⟩
  left_inv e := by
    apply Subtype.ext
    have he : (e : c.TotalSpace (F := F)) ∈ (c.localTrivialization i).source :=
      (c.localTrivialization i).mem_source.mpr (e.property.symm ▸ hx)
    have hfst : (c.localTrivialization (F := F) i e.val).1 = x :=
      ((c.localTrivialization (F := F) i).coe_fst he).trans e.property
    have hpair : (x,(c.localTrivialization (F := F) i e.val).2) =
        c.localTrivialization (F := F) i e.val := Prod.ext hfst.symm rfl
    change (c.localTrivialization (F := F) i).toOpenPartialHomeomorph.symm _ = _
    rw [hpair]
    exact (c.localTrivialization i).toPartialEquiv.left_inv he
  right_inv v := congrArg Prod.snd ((c.localTrivialization (F := F) i).apply_symm_apply' hx)

variable [DiscreteTopology F]

def coordinateMonodromy {x : X} (i : ι) (hx : x ∈ c.U i) :
    FundamentalGroup X x →* Equiv.Perm F :=
  (c.fiberCoordinate i hx).permCongrHom.toMonoidHom.comp
    (c.isCoveringMap_projection.monodromyPerm x)

theorem coordinateMonodromy_apply {x : X} (i : ι) (hx : x ∈ c.U i)
    (a : FundamentalGroup X x) (v : F) :
    c.coordinateMonodromy i hx a v = c.fiberCoordinate i hx
      (c.isCoveringMap_projection.monodromy a.asHom ((c.fiberCoordinate i hx).symm v)) := rfl

theorem exists_class_multiplier {x : X} (i : ι) (hx : x ∈ c.U i)
    (a : FundamentalGroup X x) :
    ∃ g : G,∀ v : F,c.coordinateMonodromy i hx a v = g • v := by
  have he : ∃ g : G,∀ e : c.projection (F := F) ⁻¹' {x},
      (c.localTrivialization i
        ((c.isCoveringMap_projection.monodromy a.asHom e) : c.TotalSpace (F := F))).2 =
          g • (c.localTrivialization i e).2 := by
    generalize a.asHom = q
    obtain ⟨γ⟩ := q
    exact c.exists_loop_multiplier i hx γ
  obtain ⟨g,hg⟩ := he
  refine ⟨g,fun v ↦ ?_⟩
  have h := hg ((c.fiberCoordinate i hx).symm v)
  change c.coordinateMonodromy i hx a v = g •
    c.fiberCoordinate i hx ((c.fiberCoordinate i hx).symm v) at h
  simpa only [Equiv.apply_symm_apply] using h

def monodromyElement {x : X} (i : ι) (hx : x ∈ c.U i) (a : FundamentalGroup X x) : G :=
  (c.exists_class_multiplier (F := F) i hx a).choose

theorem monodromyElement_spec {x : X} (i : ι) (hx : x ∈ c.U i)
    (a : FundamentalGroup X x) (v : F) :
    c.coordinateMonodromy i hx a v = c.monodromyElement (F := F) i hx a • v :=
  (c.exists_class_multiplier i hx a).choose_spec v

variable [FaithfulSMul G F]

/-- Endpoint transport is a homomorphism from ANNS's opposite fundamental group. -/
def monodromyRepresentation {x : X} (i : ι) (hx : x ∈ c.U i) :
    FundamentalGroup X x →* G where
  toFun := c.monodromyElement (F := F) i hx
  map_one' := by
    apply eq_of_smul_eq_smul (α := F)
    intro v
    rw [← c.monodromyElement_spec i hx, map_one, Equiv.Perm.one_apply,one_smul]
  map_mul' a b := by
    apply eq_of_smul_eq_smul (α := F)
    intro v
    rw [← c.monodromyElement_spec i hx,map_mul,Equiv.Perm.mul_apply,
      c.monodromyElement_spec i hx,c.monodromyElement_spec i hx,mul_smul]

theorem monodromyRepresentation_transport {x : X} (i : ι) (hx : x ∈ c.U i)
    (a : FundamentalGroup X x) (e : c.projection (F := F) ⁻¹' {x}) :
    c.fiberCoordinate i hx (c.isCoveringMap_projection.monodromy a.asHom e) =
      c.monodromyRepresentation (F := F) i hx a • c.fiberCoordinate i hx e := by
  have h := c.monodromyElement_spec i hx a (c.fiberCoordinate i hx e)
  change c.fiberCoordinate i hx (c.isCoveringMap_projection.monodromy a.asHom e) =
    c.monodromyElement (F := F) i hx a • c.fiberCoordinate i hx e
  simpa only [coordinateMonodromy_apply,Equiv.symm_apply_apply] using h

/-- Part (iii): the element recovered from any one point is the same representation value. -/
theorem monodromyRepresentation_unique [IsCancelSMul G F] {x : X}
    (i : ι) (hx : x ∈ c.U i) (a : FundamentalGroup X x)
    (e : c.projection (F := F) ⁻¹' {x}) {g : G}
    (hg : c.fiberCoordinate i hx (c.isCoveringMap_projection.monodromy a.asHom e) =
      g • c.fiberCoordinate i hx e) :
    g = c.monodromyRepresentation (F := F) i hx a :=
  IsCancelSMul.right_cancel _ _ (c.fiberCoordinate i hx e)
    (hg.symm.trans (c.monodromyRepresentation_transport i hx a e))

/-- Part (ii), with exactly N transitions and the final segment in chart j(N)=j(0). -/
theorem monodromyRepresentation_product [IsCancelSMul G F] {x : X}
    (γ : Path x x) (e : c.projection (F := F) ⁻¹' {x})
    (t : ℕ → unitInterval) (j : ℕ → ι) (N : ℕ)
    (ht0 : t 0 = 0) (ht1 : t (N+1) = 1) (hj : j N = j 0) (hx : x ∈ c.U (j 0))
    (ht : ∀ k ≤ N,t k ≤ t (k+1))
    (hseg : ∀ k ≤ N,MapsTo γ (Icc (t k) (t (k+1))) (c.U (j k))) :
    c.monodromyRepresentation (F := F) (j 0) hx
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
        c.transportProduct j (fun k ↦ γ (t k)) N := by
  let hp := c.isCoveringMap_projection (F := F)
  let Γ := hp.liftPath γ e (γ.source.trans e.property.symm)
  have he := c.monodromy_product_final γ e Γ (hp.liftPath_lifts _ _ _)
    (hp.liftPath_zero _ _ _) t j N ht0 ht1 ht hseg
  apply Eq.symm
  apply c.monodromyRepresentation_unique (j 0) hx
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) e
  rw [hj] at he
  change c.fiberCoordinate (j 0) hx
      (c.isCoveringMap_projection.monodromy (Path.Homotopic.Quotient.mk γ) e) =
    c.transportProduct j (fun k ↦ γ (t k)) N • c.fiberCoordinate (j 0) hx e at he
  exact he

omit [DiscreteTopology F] [FaithfulSMul G F] in
theorem fiberCoordinate_change {x : X} (i k : ι)
    (hi : x ∈ c.U i) (hk : x ∈ c.U k) (e : c.projection (F := F) ⁻¹' {x}) :
    c.fiberCoordinate i hi e = c.transition i k x • c.fiberCoordinate k hk e := by
  have h := c.coordinate_change i k e.val (e.property.symm ▸ hi) (e.property.symm ▸ hk)
  change c.fiberCoordinate i hi e =
    c.transition i k (c.projection e.val) • c.fiberCoordinate k hk e at h
  have he : c.projection e.val = x := e.property
  rw [he] at h
  exact h

/-- Part (iv): changing the local identification conjugates endpoint transport. -/
theorem monodromyRepresentation_conjugate {x : X} (i k : ι)
    (hi : x ∈ c.U i) (hk : x ∈ c.U k) (a : FundamentalGroup X x) :
    c.monodromyRepresentation (F := F) i hi a =
      c.transition i k x * c.monodromyRepresentation (F := F) k hk a *
        (c.transition i k x)⁻¹ := by
  have hmul : c.monodromyRepresentation (F := F) i hi a * c.transition i k x =
      c.transition i k x * c.monodromyRepresentation (F := F) k hk a := by
    apply eq_of_smul_eq_smul (α := F)
    intro v
    let e := (c.fiberCoordinate (F := F) k hk).symm v
    have hev : c.fiberCoordinate k hk e = v := (c.fiberCoordinate k hk).apply_symm_apply v
    have h := c.fiberCoordinate_change i k hi hk
      (c.isCoveringMap_projection.monodromy a.asHom e)
    rw [c.monodromyRepresentation_transport i hi a e,
      c.monodromyRepresentation_transport k hk a e,
      c.fiberCoordinate_change i k hi hk e,hev] at h
    simpa only [mul_smul] using h
  calc
    c.monodromyRepresentation (F := F) i hi a =
      (c.monodromyRepresentation (F := F) i hi a * c.transition i k x) *
        (c.transition i k x)⁻¹ := by simp
    _ = _ := congrArg (fun g ↦ g * (c.transition i k x)⁻¹) hmul

/-- The source is written literally in ANNS's opposite-group convention. -/
def annsMonodromy {x : X} (i : ι) (hx : x ∈ c.U i) :
    (ANNS.AlgebraicTopology.Pi1 X x)ᵐᵒᵖ →* G where
  toFun a := c.monodromyRepresentation (F := F) i hx a.unop.unop
  map_one' := (c.monodromyRepresentation (F := F) i hx).map_one
  map_mul' a b := (c.monodromyRepresentation (F := F) i hx).map_mul a.unop.unop b.unop.unop

end ANNS.CousinData.Cocycle

namespace ANNS.CousinData.Cocycle

variable {ι X G F : Type*} [TopologicalSpace X] [Group G] [TopologicalSpace G]
    [MulAction G F] [FaithfulSMul G F] (c : Cocycle ι X G)

/-- The representation of a flat datum with its original (possibly nondiscrete) group topology. -/
def flatMonodromy (hc : c.IsFlat) {x : X} (i : ι) (hx : x ∈ c.U i) :
    (ANNS.AlgebraicTopology.Pi1 X x)ᵐᵒᵖ →* G :=
  (discreteGroupEquiv G).toMonoidHom.comp
    ((c.discrete hc).annsMonodromy (F := DiscreteCopy F) i hx)

end ANNS.CousinData.Cocycle
