module

public import Oka.ReductionLocalImage
public import Oka.SupportDirect
public import Oka.DerivedSequence

/-! Support in exact sequences and higher images of a graded layer viewed on the reduction. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Reduction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {V W : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g)
variable {M N : SheafOfModules.{0} R} {L : SheafOfModules.{0} S}

open Layers Locality
variable {p : Y} (M) (q : ℕ)


def gradedIso (T : Thickening R A) :
    T.quotient M ≅ (Layers.forget T).obj (T.graded M) where
  hom := { val := {
    app := fun V => ModuleCat.ofHom (X := Sec (T.quotient M) V.unop)
      (Y := Sec ((Layers.forget T).obj (T.graded M)) V.unop)
      { toFun := fun x => x
        map_add' := fun _ _ => rfl
        map_smul' := fun a x => (T.act_map a x).symm }
    naturality := by intros; rfl } }
  inv := { val := {
    app := fun V => ModuleCat.ofHom (Y := Sec (T.quotient M) V.unop)
      (X := Sec ((Layers.forget T).obj (T.graded M)) V.unop)
      { toFun := fun x => x
        map_add' := fun _ _ => rfl
        map_smul' := fun a x => T.act_map a x }
    naturality := by intros; rfl } }
  hom_inv_id := by ext V x; rfl
  inv_hom_id := by ext V x; rfl

theorem exact_support {C : ShortComplex (SheafOfModules.{0} S)} (h : C.Exact)
    (l : p ∉ moduleSupport C.X₁) (r : p ∉ moduleSupport C.X₃) :
    p ∉ moduleSupport C.X₂ := by
  obtain ⟨V,hv,a⟩ := not_not.mp l
  obtain ⟨W,hw,b⟩ := not_not.mp r
  intro hs
  apply hs
  refine ⟨V ⊓ W,⟨hv,hw⟩,?_⟩
  intro P i s
  have hz : action C.g P s = 0 := b (i.trans inf_le_right) _
  choose D k hd t ht using fun x : P => (Transfer.exact_iff C).mp h _ _ hz x x.property
  apply local_eq _ k (fun x hx => ⟨⟨x,hx⟩,hd _⟩)
  intro x
  rw [rst_zero,← ht,a ((k x).trans (i.trans inf_le_left)) (t x),map_zero]

theorem layer_le (T : Thickening R A) (k : ℕ) :
    moduleSupport (T.layer M k) ⊆ moduleSupport M :=
  support_le (ZeroOn.layer T (zero_off M) k)

theorem graded_le (T : Thickening R A) :
    moduleSupport (T.graded M) ⊆ moduleSupport M :=
  support_le (ZeroOn.graded T (zero_off M))

theorem exact_layer (hl : p ∉ moduleSupport (Parameter.image u (T.part M) q))
    (hr : p ∉ moduleSupport (Parameter.image u ((Layers.forget T).obj (T.graded M)) q)) :
    p ∉ moduleSupport (Parameter.image u M q) := by
  have e := ((direct u.σ).rightDerived q).mapIso (gradedIso M T)
  have hq : p ∉ moduleSupport (Parameter.image u (T.quotient M) q) :=
    fun h => hr ((support_iso e).le h)
  exact exact_support ((Horseshoe.longExact (direct u.σ) (T.row_exact M)).middle q).exact hl hq

end Oka.Grauert.Reduction
