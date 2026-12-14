module

public import ANNS.ChapterI.SubdivisionCycleHomotopy

/-! # Homology of a small chain subcomplex from subdivision data

The inclusion is the actual map of kernel/image quotients. Surjectivity
uses the iterated homotopy; injectivity uses its support control. The
geometric smallness and subdivision hypotheses remain explicit, rather
than being asserted for ordinary singular chains without proof.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace ANNS.Subdivision

variable {R A B C : Type*} [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C]
    (d : A →ₗ[R] B) (g : B →ₗ[R] C) (hdg : g.comp d=0)
    (P : Submodule R B) (Q : Submodule R A) (hdQ : ∀ y ∈ Q,d y ∈ P)

def smallBoundary : Q →ₗ[R] P :=
  (d.comp Q.subtype).codRestrict P (fun y ↦ hdQ y.val y.property)

def smallDifferential : P →ₗ[R] C := g.comp P.subtype

include hdg in
theorem small_square : (smallDifferential g P).comp (smallBoundary d P Q hdQ)=0 := by
  ext y
  exact LinearMap.congr_fun hdg y.val

abbrev SmallHomology := DualHomology.Homology (smallBoundary d P Q hdQ)
  (smallDifferential g P) (small_square d g hdg P Q hdQ)

def smallCyclesInclusion : (smallDifferential g P).ker →ₗ[R] g.ker where
  toFun x := ⟨x.val.val,x.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def homologyInclusion : SmallHomology d g hdg P Q hdQ →ₗ[R] DualHomology.Homology d g hdg :=
  (DualHomology.toCycles (smallBoundary d P Q hdQ) (smallDifferential g P)
    (small_square d g hdg P Q hdQ)).range.mapQ (DualHomology.toCycles d g hdg).range
      (smallCyclesInclusion g P) (by
        rintro _ ⟨y,rfl⟩
        exact ⟨y.val,rfl⟩)

theorem homologyInclusion_mk (x : (smallDifferential g P).ker) :
    homologyInclusion d g hdg P Q hdQ (Submodule.Quotient.mk x)=
      Submodule.Quotient.mk (smallCyclesInclusion g P x) := rfl

theorem homologyInclusion_surjective
    (hrep : ∀ x,g x=0 → ∃ y ∈ P,g y=0 ∧ ∃ b,d b=x-y) :
    Function.Surjective (homologyInclusion d g hdg P Q hdQ) := by
  intro z
  obtain ⟨x,rfl⟩ := (DualHomology.toCycles d g hdg).range.mkQ_surjective z
  obtain ⟨y,hy,hgy,b,hb⟩ := hrep x.val x.property
  refine ⟨Submodule.Quotient.mk ⟨⟨y,hy⟩,hgy⟩,?_⟩
  rw [homologyInclusion_mk]
  apply (Submodule.Quotient.eq _).mpr
  refine ⟨-b,Subtype.ext ?_⟩
  change d (-b)=y-x.val
  rw [map_neg,hb]
  abel

theorem homologyInclusion_injective
    (hprim : ∀ x,g x=0 → x ∈ P → (∃ y,d y=x) → ∃ y ∈ Q,d y=x) :
    Function.Injective (homologyInclusion d g hdg P Q hdQ) := by
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm _ bot_le
  intro z hz
  obtain ⟨x,rfl⟩ := (DualHomology.toCycles (smallBoundary d P Q hdQ)
    (smallDifferential g P) (small_square d g hdg P Q hdQ)).range.mkQ_surjective z
  have hz' : (Submodule.Quotient.mk (smallCyclesInclusion g P x) : DualHomology.Homology d g hdg)=0 := hz
  obtain ⟨y,hy⟩ := (Submodule.Quotient.mk_eq_zero _).mp hz'
  obtain ⟨v,hv,hv'⟩ := hprim x.val.val x.property x.val.property
    ⟨y,congrArg Subtype.val hy⟩
  change (Submodule.Quotient.mk x : SmallHomology d g hdg P Q hdQ)=0
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  exact ⟨⟨v,hv⟩,Subtype.ext (Subtype.ext hv')⟩

variable (h : B →ₗ[R] A) (s : B →ₗ[R] B) (t : A →ₗ[R] A)
    (hs : ∀ x,g x=0 → g (s x)=0)
    (hh : ∀ x,g x=0 → d (h x)=x-s x)
    (hPs : ∀ x ∈ P,s x ∈ P) (hQh : ∀ x ∈ P,h x ∈ Q)
    (hdt : ∀ y,d (t y)=s (d y))
    (heventB : ∀ x,∃ N,(s^N) x ∈ P) (heventA : ∀ y,∃ N,(t^N) y ∈ Q)

def subdivisionHomologyEquiv : SmallHomology d g hdg P Q hdQ ≃ₗ[R] DualHomology.Homology d g hdg :=
  LinearEquiv.ofBijective (homologyInclusion d g hdg P Q hdQ)
    ⟨homologyInclusion_injective d g hdg P Q hdQ
      (fun _ hx hPx hb ↦ small_boundary_primitive d g P Q h s t hs hh hPs hQh hdt heventA hx hPx hb),
     homologyInclusion_surjective d g hdg P Q hdQ
      (fun _ hx ↦ small_cycle_representative d g P h s hs hh heventB hx)⟩

theorem subdivisionHomologyEquiv_toLinearMap :
    (subdivisionHomologyEquiv d g hdg P Q hdQ h s t hs hh hPs hQh hdt heventB heventA).toLinearMap=
      homologyInclusion d g hdg P Q hdQ := rfl

end ANNS.Subdivision
