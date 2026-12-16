module

public import Oka.FibreClasses

/-! Coherence for compact support with finite image. The fibre dimension and the order of the action of the maximal ideals are unrestricted. -/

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
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y} {V W U : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
open Cech Resolution Montel SiteSections
variable {M : SheafOfModules.{0} A.R} {Z : Set X}
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] [T2Space Y]
variable (g : Map A B f) (J : InjectiveResolution M) {q : ℕ}


theorem compact_finite_image (sm : Smooth A) (a : Atlas A) (b : Atlas B)
    (bc : B.Calculus) (hM : Coherent A.R M)
    (hz : IsCompact Z) (hm : ZeroOn M ⟨Zᶜ,hz.isClosed.isOpen_compl⟩)
    (hi : (f '' Z).Finite) (q : ℕ) :
    Coherent B.R (((direct g.ringMap).rightDerived q).obj M) := by
  let L := injectiveResolution M
  apply coherent_via_iso (Cech.iso g.ringMap L q)
  let F := H g.ringMap L q
  obtain ⟨C⟩ := Blocks.six a hz
  obtain ⟨s,hs,he⟩ := Blocks.finite_sections sm g L bc hM C
    (Blocks.supported hz.isClosed hm C.cover) q
  let D (p : Y) : Opens Y := ⟨(f '' Z \ {p})ᶜ,hi.sdiff.isClosed.isOpen_compl⟩
  have hd (p : Y) : p ∈ D p := fun t => t.2 rfl
  have sp (p : Y) (V : Opens Y) (i : V ≤ D p) (w : Sec F V) :
      w ∈ Submodule.span (constants B V) (rst F le_top '' s) := by
    have hv (x : X) (hx : x ∈ Z) (h : f x ∈ V) : f x = p := by
      by_contra hn
      exact (i h) ⟨mem_image_of_mem _ hx,hn⟩
    obtain ⟨t,rfl⟩ := image_lift g L hz.isClosed hm hv w
    exact const_cut (he t) le_top
  constructor
  · apply Thickening.finite_of
    intro p
    let _ := hs.fintype
    refine ⟨⊤,trivial,s,inferInstance,Subtype.val,?_⟩
    intro V i w _y hy
    let k : V ⊓ D _y ≤ V := inf_le_left
    refine ⟨_,k,⟨hy,hd _y⟩,?_⟩
    have e := const_span (sp _y _ inf_le_right (rst F k w))
    rw [Thickening.spanAt]
    have eq : range (fun u : s => rst F (k.trans i) u.val) = rst F (k.trans i) '' s := by
      ext y
      exact ⟨by rintro ⟨u,rfl⟩; exact ⟨u.val,u.property,rfl⟩,
        by rintro ⟨u,hu,rfl⟩; exact ⟨⟨u,hu⟩,rfl⟩⟩
    rw [eq]
    exact e
  · intro U n φ
    apply kernel_of_solved
    intro p hp
    obtain ⟨V,i,hv,h⟩ := b p (U ⊓ D p) ⟨hp,hd p⟩
    have hc := finiteConstants_on V hs (fun W j => sp p W (j.trans (i.trans inf_le_right)))
    exact solved_from_open (i.trans inf_le_left) hv (hc.stein h) _

/-- The coefficients may have arbitrary infinitesimal thickness along these fibres. -/
theorem proper_over_finite_set (sm : Smooth A) (a : Atlas A) (b : Atlas B)
    (bc : B.Calculus) (hf : IsProperMap f) (hM : Coherent A.R M)
    {K : Set Y} (hk : K.Finite) (hm : ZeroOn M (pre f ⟨Kᶜ,hk.isClosed.isOpen_compl⟩))
    (q : ℕ) : Coherent B.R (((direct g.ringMap).rightDerived q).obj M) :=
  compact_finite_image g sm a b bc hM (hf.isCompact_preimage hk.isCompact) hm
    (hk.subset (image_preimage_subset f K)) q

end Oka.Grauert
