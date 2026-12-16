module

public import Oka.ModuleSupport

/-! Properness on the support, its compactness criterion and localization in the base. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open AnalyticSheaf Transfer Stein
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {M N : SheafOfModules.{0} R} {U V W : Opens X} {p : X}
variable {Y : Type} [TopologicalSpace Y] {f : TopCat.of X ⟶ TopCat.of Y}



/-- The restriction to the closed support is proper, even if f is not. -/
def ProperSupport (f : TopCat.of X ⟶ TopCat.of Y) (M : SheafOfModules.{0} R) :=
  IsProperMap (fun x : moduleSupport M => f x.val)

theorem properSupport_of_proper (h : IsProperMap f) (M : SheafOfModules.{0} R) :
    ProperSupport f M :=
  h.comp (support_closed M).isClosedEmbedding_subtypeVal.isProperMap

theorem ProperSupport.compact (h : ProperSupport f M) {K : Set Y} (hk : IsCompact K) :
    IsCompact (moduleSupport M ∩ f ⁻¹' K) := by
  have e : (Subtype.val '' ((fun x : moduleSupport M => f x.val) ⁻¹' K)) =
      moduleSupport M ∩ f ⁻¹' K := by
    ext x
    exact ⟨by rintro ⟨y,hy,rfl⟩; exact ⟨y.property,hy⟩,fun hx => ⟨⟨x,hx.1⟩,hx.2,rfl⟩⟩
  rw [← e]
  exact (IsProperMap.isCompact_preimage h hk).image continuous_subtypeVal

theorem ProperSupport.neighbourhood (h : ProperSupport f M) {y : Y} (D : Opens X)
    (hc : ∀ x ∈ moduleSupport M, f x = y → x ∈ D) :
    ∃ V : Opens Y, y ∈ V ∧ Carries M (pre f V) D := by
  let u (x : moduleSupport M) := f x.val
  let L : Set (moduleSupport M) := Subtype.val ⁻¹' (D : Set X)ᶜ
  have e : IsClosed (u '' L) :=
    IsProperMap.isClosedMap h _ (D.isOpen.isClosed_compl.preimage continuous_subtypeVal)
  refine ⟨⟨(u '' L)ᶜ,e.isOpen_compl⟩,?_,?_⟩
  · rintro ⟨x,hx,he⟩
    exact hx (hc x x.property he)
  · intro x hx hs
    exact Classical.byContradiction fun hn => hx ⟨⟨x,hs⟩,hn,rfl⟩

theorem ProperSupport.closed_image (h : ProperSupport f M) :
    IsClosed (f '' moduleSupport M) := by
  have e : (fun x : moduleSupport M => f x.val) '' univ = f '' moduleSupport M := by
    ext x
    exact ⟨by rintro ⟨z,_,rfl⟩; exact ⟨z,z.property,rfl⟩,
      by rintro ⟨z,hz,rfl⟩; exact ⟨⟨z,hz⟩,trivial,rfl⟩⟩
  rw [← e]
  exact IsProperMap.isClosedMap h _ isClosed_univ

theorem ProperSupport.comp {Z : Type} [TopologicalSpace Z] (h : ProperSupport f M)
    {j : TopCat.of Y ⟶ TopCat.of Z} (hj : IsProperMap j) :
    ProperSupport (f ≫ j) M := by
  have e := hj.comp (show IsProperMap (fun x : moduleSupport M => f x.val) from h)
  exact e

variable [T2Space Y] [LocallyCompactSpace Y]

theorem properSupport_iff :
    ProperSupport f M ↔ ∀ K : Set Y, IsCompact K → IsCompact (moduleSupport M ∩ f ⁻¹' K) := by
  refine ⟨fun h _ hk => h.compact hk,fun h => ?_⟩
  apply isProperMap_iff_isCompact_preimage.mpr
  refine ⟨f.hom.continuous.comp continuous_subtypeVal,?_⟩
  intro K hk
  apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
  convert h K hk using 1
  ext x
  exact ⟨by rintro ⟨y,hy,rfl⟩; exact ⟨y.property,hy⟩,fun hx => ⟨⟨x,hx.1⟩,hx.2,rfl⟩⟩

theorem properSupport_of_compact (f : TopCat.of X ⟶ TopCat.of Y)
    (h : IsCompact (moduleSupport M)) : ProperSupport f M :=
  properSupport_iff.mpr fun _ hk => h.inter_right (hk.isClosed.preimage f.hom.continuous)

theorem ProperSupport.mono {S : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
    {L : SheafOfModules.{0} S} (h : ProperSupport f M) (i : moduleSupport L ⊆ moduleSupport M) :
    ProperSupport f L :=
  properSupport_iff.mpr fun _ hk => (h.compact hk).of_isClosed_subset
    ((support_closed L).inter (hk.isClosed.preimage f.hom.continuous))
    (fun _ hx => ⟨i hx.1,hx.2⟩)

theorem ProperSupport.restrict (h : ProperSupport f M) (D : Opens Y) :
    ProperSupport (Locality.part f D) (Open.restrict (pre f D) M) := by
  let _ := D.isOpen.locallyCompactSpace
  apply properSupport_iff.mpr
  intro K hk
  have hK : IsCompact (Subtype.val '' K) := hk.image continuous_subtypeVal
  let P := pre f D
  let Z : Set P := Subtype.val ⁻¹' moduleSupport M ∩ (Locality.part f D) ⁻¹' K
  have hz : IsCompact Z := by
    apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
    convert h.compact hK using 1
    ext x
    constructor
    · rintro ⟨y,⟨hy,hy'⟩,rfl⟩
      exact ⟨hy,_,hy',rfl⟩
    · rintro ⟨hs,y,hy,e⟩
      let t : P := ⟨x,show f x ∈ D from e ▸ y.property⟩
      exact ⟨t,⟨hs,show Locality.part f D t ∈ K from
        (show y = Locality.part f D t from Subtype.ext e) ▸ hy⟩,rfl⟩
  exact hz.of_isClosed_subset
    ((support_closed _).inter (hk.isClosed.preimage (Locality.part f D).hom.continuous))
    (fun _ hx => ⟨support_restrict M P hx.1,hx.2⟩)

end Oka.Grauert
