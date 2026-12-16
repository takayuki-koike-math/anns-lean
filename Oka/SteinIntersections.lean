module

public import Oka.SteinChartRestriction
public import Oka.GrauertCover

/-! The analytic geometry of a relative Stein cover. Compact hulls are trapped
in the intersection of two compact bounds by restricting holomorphic functions. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein AnalyticSheaf Transfer
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {U V W : Opens X} {I : Type} {j : X → Y}


/-- Holomorphic maps given by pullback on the actual structure sheaves. -/
structure Map (A : Functions X) (B : Functions Y) (f : TopCat.of X ⟶ TopCat.of Y) where
  ringMap : B.R ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj A.R
  ev : ∀ {V : Opens Y} (a : Coeff B.R V) (x : pre f V),
    A.ev x (pull ringMap V a) = B.ev ⟨f x,x.property⟩ a

def Map.id (A : Functions X) : Map A A (𝟙 (TopCat.of X)) where
  ringMap := 𝟙 _
  ev _ _ := rfl

variable {f : TopCat.of X ⟶ TopCat.of Y} {D : Opens Y}

theorem Map.pull_global (g : Map A B f) (i : W ≤ pre f D) (b : (onOpen B D).Global) :
    ∃ a : (onOpen A W).Global, ∀ x : W,
      (onOpen A W).val a x = (onOpen B D).val b ⟨f x,i x.property⟩ := by
  let k := (Open.up_le W (Y := ⊤)).trans (i.trans (pre_le f (Open.up_top D)))
  refine ⟨ρ A.R k (pull g.ringMap _ b),fun x => ?_⟩
  let z : Open.up W ⊤ := ⟨x.val,Open.up_top W x.property⟩
  exact (A.res k z _).trans (g.ev b _)

theorem hull_maps {j : X → Y}
    (h : ∀ b : B.Global, ∃ a : A.Global, ∀ x, A.val a x = B.val b (j x))
    {K : Set X} : MapsTo j (A.hull K) (B.hull (j '' K)) := by
  intro x hx s r hr
  obtain ⟨a,ha⟩ := h s
  rw [← ha]
  exact hx a r (fun y hy => by rw [ha]; exact hr _ (mem_image_of_mem _ hy))

/-- Holomorphic preimages intersected with Stein opens are Stein.
The preimage alone need not be Stein. -/
theorem SteinOpen.graph [T2Space Y] (h : SteinOpen A U) (g : Map A B f)
    (hD : SteinOpen B D) : SteinOpen A (pre f D ⊓ U) := by
  let W := pre f D ⊓ U
  let i : W ≤ U := inf_le_right
  let k : W ≤ pre f D := inf_le_left
  let l : W → U := Set.inclusion i
  let r : W → D := fun x => ⟨f x,k x.property⟩
  have cl : Continuous l := (chart_of_le A i).emb.continuous
  have cr : Continuous r :=
    (f.hom.continuous.comp continuous_subtypeVal).subtype_mk _
  apply (chart_of_le A i).stein h
  intro K hK
  let L := (onOpen A U).hull (l '' K)
  let T := (onOpen B D).hull (r '' K)
  have hL : IsCompact (Subtype.val '' L) :=
    (IsStein.convex h _ (hK.image cl)).image continuous_subtypeVal
  have hT : IsCompact (Subtype.val '' T) :=
    (IsStein.convex hD _ (hK.image cr)).image continuous_subtypeVal
  let C := (Subtype.val '' L) ∩ f ⁻¹' (Subtype.val '' T)
  have hc : IsCompact C := hL.inter_right (hT.isClosed.preimage f.hom.continuous)
  have sub : C ⊆ (W : Set X) := by
    rintro x ⟨⟨y,_,hy⟩,⟨z,_,hz⟩⟩
    exact ⟨show f x ∈ D from hz ▸ z.property,hy ▸ y.property⟩
  have hw : IsCompact ((Subtype.val : W → X) ⁻¹' C) := by
    apply W.isOpen.isOpenEmbedding_subtypeVal.isEmbedding.isCompact_iff.mpr
    have eq : (Subtype.val : W → X) '' (Subtype.val ⁻¹' C) = C :=
      Set.image_preimage_eq_of_subset (by rwa [Subtype.range_val])
    exact (congrArg IsCompact eq).mpr hc
  apply hw.of_isClosed_subset ((onOpen A W).hull_closed K)
  intro x hx
  have hl : l x ∈ L := hull_maps (A := onOpen A W) (B := onOpen A U) (j := l)
    (chart_of_le A i).globals hx
  have hr : r x ∈ T := hull_maps (A := onOpen A W) (B := onOpen B D) (j := r)
    (g.pull_global k) hx
  exact ⟨⟨l x,hl,rfl⟩,⟨r x,hr,rfl⟩⟩

theorem SteinOpen.inter [T2Space X] (h : SteinOpen A U) (k : SteinOpen A V) :
    SteinOpen A (U ⊓ V) := k.graph (Map.id A) h

theorem finite_stein [T2Space X] (Ω : I → Opens X) (h : ∀ i, SteinOpen A (Ω i))
    (s : Finset I) (hs : s.Nonempty) : SteinOpen A (s.inf Ω) := by
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert i s _ ih =>
    rw [Finset.inf_insert]
    rcases s.eq_empty_or_nonempty with h₀|h₀
    · rw [h₀,Finset.inf_empty,inf_top_eq]
      exact h i
    exact (h i).inter (ih h₀)

theorem SteinOpen.acyclic [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    (h : SteinOpen A U) {M : SheafOfModules.{0} A.R} (hM : Coherent A.R M) :
    Acyclic M U := by
  let _ : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  exact (IsStein.cartan h (F := Open.restrict U M) (Open.coherent U hM)).2

/-- Local model of a reduced analytic space by Stein neighbourhoods. -/
def Atlas (A : Functions X) : Prop :=
  ∀ (x : X) (U : Opens X), x ∈ U → ∃ V : Opens X, V ≤ U ∧ x ∈ V ∧ SteinOpen A V

end Oka.Grauert
