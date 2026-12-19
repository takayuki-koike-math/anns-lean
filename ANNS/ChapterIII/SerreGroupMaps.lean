module

public import ANNS.ChapterIII.SerreSheafGroup

/-! # ANNS III.2.121. Functoriality and additivity over the constant complex scalars -/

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

namespace Serre

open Atlas HolBundle HolBundle.Presentation Dolbeault AnalyticGeometry
open ANNS.NonnegativeCohomology
open ANNS.ChapterII.Ringed.Descent.Frame
open scoped CousinData.Vector Bundle
variable {A : Atlas X} {x : X} {r s p q l : ℕ}
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
set_option maxHeartbeats 2150000

namespace Group
attribute [local instance] ANNS.ChapterII.sections_additive
variable {M N P : Coefficients A} (q : ℕ)

/-- The map on II.3.61, with scalars restricted to constant sections. -/
def act (f : M ⟶ N) : Group A M q →ₗ[ℂ] Group A N q where
  toFun x := (Underlying.D _ q).map f x
  map_add' x y := map_add ((Underlying.D _ q).map f).hom x y
  map_smul' z x := map_smul ((Underlying.D _ q).map f).hom (A.object.scalar z) x

theorem act_comp (f : M ⟶ N) (g : N ⟶ P) (x : Group A M q) :
    act q g (act q f x) = act q (f ≫ g) x := by
  change _ = (Underlying.D _ q).map (f ≫ g) x
  rw [Functor.map_comp]
  rfl

@[simp] theorem act_id (x : Group A M q) : act q (𝟙 M) x = x := by
  change (Underlying.D _ q).map (𝟙 M) x = _
  rw [CategoryTheory.Functor.map_id]
  rfl

/-- Applying the derived functor to a sum can be computed using the sum
of any two lifts to injective resolutions. -/
theorem derived_additive {C D : Type*} [Category* C] [Category* D] [Abelian C]
    [HasInjectiveResolutions C] [Abelian D] (F : C ⥤ D) [F.Additive] (k : ℕ) :
    (F.rightDerived k).Additive where
  map_add {L R} {f g} := by
    let I := injectiveResolution L
    let J := injectiveResolution R
    let a := InjectiveResolution.desc f J I
    let b := InjectiveResolution.desc g J I
    have h : I.ι.f 0 ≫ (a + b).f 0 = (f + g) ≫ J.ι.f 0 := by
      simp only [a, b, HomologicalComplex.add_f_apply, Preadditive.comp_add,
        InjectiveResolution.desc_commutes_zero, Preadditive.add_comp]
    apply (cancel_mono (J.isoRightDerivedObj F k).hom).mp
    rw [InjectiveResolution.isoRightDerivedObj_hom_naturality (f+g) I J (a+b) h F k,
      Preadditive.add_comp,
      InjectiveResolution.isoRightDerivedObj_hom_naturality f I J a
        (InjectiveResolution.desc_commutes_zero _ _ _) F k,
      InjectiveResolution.isoRightDerivedObj_hom_naturality g I J b
        (InjectiveResolution.desc_commutes_zero _ _ _) F k,
      Functor.map_add, Preadditive.comp_add]

local instance d_additive (A : Atlas X) (q : ℕ) :
    (Underlying.D (Modules.ring A.object.space.toRingedSpace) q).Additive := by
  unfold Underlying.D sheafCohomology
  exact derived_additive _ q

def atClass (x : Group A M q) : (M ⟶ N) →+ Group A N q where
  toFun f := act q f x
  map_zero' := by
    change (Underlying.D _ q).map (0 : M ⟶ N) x = _
    rw [Functor.map_zero]
    rfl
  map_add' f g := by
    change (Underlying.D _ q).map (f + g) x = _
    rw [Functor.map_add]
    rfl

@[simp] theorem act_zero (x : Group A M q) : act q (0 : M ⟶ N) x = 0 :=
  map_zero (atClass (N := N) q x)

theorem act_sum {ι : Type} [Fintype ι] (f : ι → (M ⟶ N)) (x : Group A M q) :
    act q (∑ i, f i) x = ∑ i, act q (f i) x :=
  map_sum (atClass (N := N) q x) f Finset.univ

end Group

end Serre

end ANNS.ChapterIII.ComplexGeometry
