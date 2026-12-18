module

public import Oka.SmoothLocusPoint
public import Oka.ForsterReducedChart

/-! Euclidean models from stalk-surjective local embeddings with interior image. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.SmoothLocus
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 250000
open Transfer Stein AnalyticSheaf AnalyticSpace AnalyticSets AnalyticDimension FibreDimension Normalize Cartan AnalyticGerm
open scoped ENat
variable {X Y Z W : AnalyticSpace} {E F L K S T : Set X} {D U : Set Y}
variable {f : X ⟶ Y} {n d q : ℕ}
variable {x : X} {y : Y} {m : ℕ}
variable {I : Type} [Fintype I] {V : Opens (Coordinates.space I)}

theorem reg_of_euclidean {A : Type} [TopologicalSpace A] {B : Functions A} {x : A}
    {u : A → I → ℂ} {v : (I → ℂ) → A} (t : Normalize.Model B univ u v x) : x ∈ reg B :=
  t.reg_iff.mpr ⟨trivial,id,analyticAt_id,Eventually.of_forall fun _ => ⟨trivial,fun _ => rfl⟩⟩

theorem reg_of_open {A : Type} [TopologicalSpace A] {B : Functions A} {U : Opens A}
    {p : U} (h : p ∈ reg (onOpen B U)) : p.val ∈ reg B := by
  obtain ⟨r,w,j,c⟩ := model_of_reg h
  let u := Function.extend (Subtype.val : U → A) w (fun _ => 0)
  have e : ∀ z : U, u z = w z := Subtype.val_injective.extend_apply w _
  apply reg_of_euclidean (u := u) (v := Subtype.val ∘ j)
  rw [Normalize.Model,← U.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq p, eventually_map]
  exact c.mono fun _ t => param_of_open t e

theorem ambient_hol (j : X ⟶ Coordinates.space I) (s : Function.Surjective (j.stalkMap x))
    (a : X → ℂ) : Hol X.A x a ↔ ∃ g : (I → ℂ) → ℂ, AnalyticAt ℂ g (j.base x).val ∧
      a =ᶠ[𝓝 x] (fun z => g (j.base z).val) := by
  constructor
  · intro h
    obtain ⟨r,k⟩ := AnalyticGerm.of_hol h
    obtain ⟨g,t,m⟩ := Forster.chart_rep j x s r
    exact ⟨g,t,k.eq m⟩
  rintro ⟨g,t,b⟩
  obtain ⟨_,k⟩ := AnalyticGerm.of_hol ((Coordinates.model (j.base x)).pull t)
  exact (k.pull j.hol (x := x)).hol.congr b.symm

theorem image_model (j : X ⟶ Coordinates.space I)
    (s : ∀ z, Function.Surjective (j.stalkMap z))
    (h : Topology.IsEmbedding (fun z => (j.base z).val))
    (t : range (fun z => (j.base z).val) ∈ 𝓝 (j.base x).val) : x ∈ reg X.A := by
  let u := fun z => (j.base z).val
  have : Nonempty X := ⟨x⟩
  obtain ⟨v,e⟩ := Function.injective_iff_hasLeftInverse.mp h.injective
  apply reg_of_euclidean (u := u) (v := v)
  filter_upwards [(h.continuous.tendsto x).eventually (eventually_eventually_nhds.mpr (show ∀ᶠ z in 𝓝 (u x), z ∈ range u from t))]
    with y hy
  have a : ∀ᶠ z in 𝓝[univ] (u y), u (v z) = z := by
    rw [nhdsWithin_univ]
    filter_upwards [hy] with z hz
    obtain ⟨w,rfl⟩ := hz
    exact congrArg u (e w)
  refine ⟨trivial,⟨0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,
    Eventually.of_forall fun _ => iff_of_true trivial (fun i => Fin.elim0 i)⟩,
    h.continuous.continuousAt,h.tendsto_nhds_iff.mpr ?_,e y,a,ambient_hol j (s y)⟩
  exact (tendsto_id.mono_left nhdsWithin_le_nhds).congr' (a.mono fun _ he => he.symm)
end Oka.Grauert.AnalyticSpace.SmoothLocus
