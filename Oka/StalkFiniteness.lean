module

public import Oka.ModuleStalk
public import Oka.FibreCoherence

/-! Finite generation over constants on stalks of direct images, and passage back to coherent modules for finite support. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AtPoint
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf SiteSections
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {U V W T : Opens Y} {p : Y} {I J L : Type}
variable {M N F : SheafOfModules.{0} B.R}


abbrev Small (M : SheafOfModules.{0} B.R) (p : Y) :=
  (⊤ : Submodule (K B) (G M p)).FG

def isolated (M : SheafOfModules.{0} B.R) (p : Y) (U : Opens Y) :=
  ∀ W : Opens Y, W ≤ U → p ∉ W → ∀ t : Sec M W, t = 0

theorem germ_global [T2Space Y] (h : isolated M p U) (hp : p ∈ U) (x : G M p) :
    ∃ s : Sec M ⊤, germ M (show p ∈ (⊤ : Opens Y) from trivial) s = x := by
  obtain ⟨V,i,hv,t,rfl⟩ := repr x hp
  let L : Opens Y := ⟨{p}ᶜ,isClosed_singleton.isOpen_compl⟩
  have e : V ⊔ L = ⊤ := top_unique fun y _ => by
    by_cases he : y = p
    · exact Or.inl (he.symm ▸ hv)
    · exact Or.inr he
  have he : rst M (inf_le_left (b := L)) t = rst M inf_le_right 0 :=
    (h (V ⊓ L) (inf_le_left.trans i) (fun a => a.2 rfl) _).trans (rst_zero _ _).symm
  obtain ⟨s,hs,_⟩ := Cartan.glue_two (under M) t 0 he
  refine ⟨rst M e.ge s,?_⟩
  rw [at_res,← at_res (show V ≤ V ⊔ L from le_sup_left) hv]
  exact congrArg (germ M hv) hs

theorem germ_ext [T2Space Y] (h : isolated M p U) (i : V ≤ U) (hp : p ∈ V)
    {x y : Sec M V} (e : germ M hp x = germ M hp y) : x = y := by
  obtain ⟨W,hw,k,j,he⟩ := common e
  let Q : Opens Y := V ⊓ ⟨{p}ᶜ,isClosed_singleton.isOpen_compl⟩
  let D (b : Bool) := if b then W else Q
  have le (b : Bool) : D b ≤ V := by cases b; exact inf_le_left; exact k
  apply local_eq M le
  · intro z hz
    by_cases ez : z = p
    · exact ⟨true,ez.symm ▸ hw⟩
    · exact ⟨false,hz,ez⟩
  intro b
  cases b
  · exact (h Q (inf_le_left.trans i) (fun a => a.2 rfl) _).trans
      (h Q (inf_le_left.trans i) (fun a => a.2 rfl) _).symm
  · exact he

theorem Small.spans [T2Space Y] (hf : Small M p) (h : isolated M p U) (hp : p ∈ U) :
    ∃ s : Set (Sec M ⊤), s.Finite ∧ ∀ (V : Opens Y), V ≤ U → ∀ w : Sec M V,
      w ∈ Submodule.span (constants B V) (rst M le_top '' s) := by
  obtain ⟨S,hs⟩ := hf
  choose t ht using fun j : S => germ_global h hp j.val
  refine ⟨range t,Set.finite_range _,?_⟩
  intro V i w
  by_cases hv : p ∈ V
  · have hw : germ M hv w ∈ Submodule.span (K B) (range (fun j : S => j.val)) := by
      rw [show range (fun j : S => j.val) = (S : Set _) from Subtype.range_coe,hs]
      exact Submodule.mem_top
    obtain ⟨b,hb⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hw
    have e : (∑ j, ρ B.R (le_top (a := V)) (b j).val • rst M le_top (t j)) = w := by
      apply germ_ext h i hv
      rw [at_sum]
      simpa only [at_scale,at_res,ht] using hb
    rw [← e]
    apply Submodule.sum_mem
    intro j _
    obtain ⟨a,ha⟩ := (b j).property
    apply Submodule.smul_mem _ (⟨ρ B.R le_top (b j).val,a,
      fun x => (B.res _ _ _).trans (ha _)⟩ : constants B V)
    exact Submodule.subset_span (mem_image_of_mem _ (mem_range_self j))
  · rw [h V i hv w]
    exact Submodule.zero_mem _


theorem coherent_isolated [T2Space Y] (b : Atlas B) (hf : ∀ p, Small F p)
    (h : ∀ p, ∃ U : Opens Y, p ∈ U ∧ isolated F p U) : Coherent B.R F := by
  choose D hd he using h
  constructor
  · apply Thickening.finite_of
    intro p
    obtain ⟨s,hs,sp⟩ := (hf p).spans (he p) (hd p)
    let _ := hs.fintype
    refine ⟨D p,hd p,s,inferInstance,fun j => rst F le_top j.val,?_⟩
    intro V i w _y hy
    refine ⟨V,le_rfl,hy,?_⟩
    have e := const_span (sp V i w)
    simp only [Thickening.spanAt,rst_rst,rst_id]
    have eq : range (fun u : s => rst F (le_top (a := V)) u.val) = rst F (le_top (a := V)) '' s := by
      ext y
      exact ⟨by rintro ⟨u,rfl⟩; exact ⟨u.val,u.property,rfl⟩,
        by rintro ⟨u,hu,rfl⟩; exact ⟨⟨u,hu⟩,rfl⟩⟩
    rw [eq]
    exact e
  · intro U n φ
    apply kernel_of_solved
    intro p hp
    obtain ⟨V,i,hv,h⟩ := b p (U ⊓ D p) ⟨hp,hd p⟩
    obtain ⟨s,hs,sp⟩ := (hf p).spans (he p) (hd p)
    have hc := finiteConstants_on V hs (fun W j => sp W (j.trans (i.trans inf_le_right)))
    exact solved_from_open (i.trans inf_le_left) hv (hc.stein h) _


section
open Stein AnalyticSheaf Transfer
variable {X : Type} [TopologicalSpace X]
variable {A : Functions X}
variable {f : TopCat.of X ⟶ TopCat.of Y}


open Cech Resolution Montel SiteSections
variable {D : SheafOfModules.{0} A.R} {Z : Set X}
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] [T2Space Y]
variable (g : Map A B f) (J : InjectiveResolution D) {q : ℕ}
theorem small_image (sm : Smooth A) (a : Atlas A) (bc : B.Calculus)
    (hf : IsProperMap f) (hD : Coherent A.R D)
    {S : Set Y} (hs : S.Finite) (hm : ZeroOn D (pre f ⟨Sᶜ,hs.isClosed.isOpen_compl⟩))
    (q : ℕ) (p : Y) : Small (H g.ringMap J q) p := by
  let Z : Set X := f ⁻¹' S
  have hz : IsCompact Z := hf.isCompact_preimage hs.isCompact
  obtain ⟨C⟩ := Blocks.six a hz
  obtain ⟨s,ht,he⟩ := Blocks.finite_sections sm g J bc hD C
    (Blocks.supported hz.isClosed hm C.cover) q
  let L := H g.ringMap J q
  let r := germ L (show p ∈ (⊤ : Opens Y) from trivial)
  let V : Opens Y := ⟨(S \ {p})ᶜ,hs.sdiff.isClosed.isOpen_compl⟩
  rw [Small,Submodule.fg_def]
  refine ⟨r '' s,ht.image _,top_unique ?_⟩
  intro x _
  obtain ⟨W,i,hw,y,rfl⟩ := repr x (show p ∈ V from fun t => t.2 rfl)
  have hv (x : X) (hx : x ∈ Z) (h : f x ∈ W) : f x = p := by
    by_contra hn
    exact (i h) ⟨hx,hn⟩
  obtain ⟨t,rfl⟩ := image_lift g J hz.isClosed hm hv y
  rw [at_res]
  have h := he t
  generalize action (π g.ringMap J q) ⊤ t = w at h ⊢
  induction h using Submodule.span_induction with
  | mem _ hx => exact Submodule.subset_span (mem_image_of_mem _ hx)
  | zero => rw [at_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ u v => rw [at_add]; exact Submodule.add_mem _ u v
  | smul c z _ u =>
    have e := at_scale (M := L) (show p ∈ (⊤ : Opens Y) from trivial) c z
    rw [ρ_id] at e
    change germ L (show p ∈ (⊤ : Opens Y) from trivial) (c.val • z) ∈ _
    rw [e]
    exact Submodule.smul_mem _ _ u
end

end Oka.Grauert.AtPoint
