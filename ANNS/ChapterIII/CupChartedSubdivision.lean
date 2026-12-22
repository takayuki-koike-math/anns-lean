module

public import ANNS.ChapterIII.CupIntegerFormula
public import ANNS.ChapterI.SmallSingularRelativeCover
public import ANNS.ChapterI.IntegralSimplicialUniversalCoefficients
public import ANNS.ChapterI.ShrinkingCovers

/-! # Small charted simplices for ANNS III.2 (202)–(203) -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5400

open CategoryTheory Set Function Filter TopologicalSpace
open scoped ContDiff Classical Topology Simplicial
open ANNS ANNS.SimplexCurrents ANNS.SimplexFormStokes
open ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.Bidegree ANNS.ChapterIII.Bidegree.WithFrame
namespace ANNS.ChapterIII.IntersectionCup
open ComplexGeometry ComplexGeometry.HolBundle ComplexGeometry.HolBundle.Presentation
open Bidegree.WithFrame.Connection ComplexGeometry.ChernProduct
open Dolbeault.ScalarForms Dolbeault.ScalarForms.Smooth.Flatness
open CurrentDR CurrentDR.Pairing
open ANNS.Integral.SimplicialCochains
open ANNS.SmallSingular (singular)
variable {M : TopCat.{0}} {A : Atlas M} {Y : SSet.{0}} {p q n : ℕ}

namespace ChartedSubdivision

/-- Keep a smooth extension in a single coordinate display. Its inverse image
has a smooth expression even in charts containing just a subsimplex. -/
def Admissible (A : Atlas M) (s : (singular M) _⦋p⦌) : Prop :=
  ∃ (a : (line A).Display) (τ : ModelSpace p → H a.dim), Near τ a.domain ∧
    ∀ x : SimplexCategory.toTop.{0}.obj ⦋p⦌,
      s.down.hom x = a.e.symm (τ (fromStandard p x.down).val)

theorem inverse_smooth (a : (line A).Display) {τ : ModelSpace p → H a.dim}
    (h : Near τ a.domain) : InCharts A (a.e.symm ∘ τ) := by
  intro b hb ht
  let c := a.cut ⟨b.e.source,b.e.open_source⟩
  have hc := Near.shrink (Ω:=a.domain) (W:=c.domain) h
    (fun _ hx => ⟨(h.maps hx).1,(h.maps hx).2,ht hx⟩)
  have hf : Substitution (b.e ∘ a.e.symm) c.domain ⟨b.e.target,b.e.open_target⟩ :=
    ⟨fun _ hy => c.analytic hy (Atlas.good_chart hb (c.from_domain hy).2),
     fun _ hy => b.e.map_source (c.from_domain hy).2⟩
  exact Near.compose (Ω:=c.domain) hc hf

theorem precomp {s : (singular M) _⦋p⦌} (h : Admissible A s)
    {t : (singular M) _⦋q⦌} (f : ModelSpace q → ModelSpace p)
    (hf : ContDiff ℝ ∞ f) (hm : MapsTo f (simplex q) (simplex p))
    (he : ∀ x : SimplexCategory.toTop.{0}.obj ⦋q⦌, ∃ y : SimplexCategory.toTop.{0}.obj ⦋p⦌,
      t.down.hom x = s.down.hom y ∧ f (fromStandard q x.down).val = (fromStandard p y.down).val) :
    Admissible A t := by
  obtain ⟨a,τ,⟨U,o,e,r,u⟩,hs⟩ := h
  refine ⟨a,τ ∘ f,⟨_,o.preimage hf.continuous,fun _ hx => e (hm hx),
    r.comp hf.contDiffOn (mapsTo_preimage _ _),u.comp (mapsTo_preimage _ _)⟩,?_⟩
  intro x
  obtain ⟨y,hy,hxy⟩ := he x
  rw [hy,hs,comp_apply,hxy]

def charted (A : Atlas M) : (singular M).Subcomplex where
  obj _ := {s | Admissible A s}
  map f s hs := by
    let g := f.unop.toOrderHom
    exact precomp hs (parameterMap g) (parameterMap_smooth g)
      (fun _ hx => parameterMap_mem g hx)
      (fun x => ⟨ULift.up (x.down.map g),rfl,parameterMap_standard g x.down⟩)

abbrev Space (A : Atlas M) : SSet.{0} := charted A

theorem lift_mem (D : Diagram A Y) (c : D.Charted) (s : Y _⦋p⦌) :
    (D.ordinary c).app s ∈ (charted A).obj _ := by
  obtain ⟨a,ha⟩ := c s
  exact ⟨a,a.e ∘ D.param s,(D.smooth s).display a ha,fun x =>
    (a.e.left_inv (a.source (ha (fromStandard p x.down).property))).symm⟩

def lift (D : Diagram A Y) (c : D.Charted) : FaceMap Y (Space A) where
  app s := ⟨(D.ordinary c).app s,lift_mem D c s⟩
  face s i := Subtype.ext ((D.ordinary c).face s i)

theorem realize (s : (Space A) _⦋p⦌) :
    ∃ σ : ModelSpace p → M, InCharts A σ ∧ (∃ a : (line A).Display,Fits σ a.base) ∧
      ∀ x : SimplexCategory.toTop.{0}.obj ⦋p⦌,
        s.val.down.hom x = σ (fromStandard p x.down).val := by
  obtain ⟨a,τ,h,he⟩ := (show Admissible A s.val from s.property)
  exact ⟨a.e.symm ∘ τ,inverse_smooth a h,⟨a,fun _ hx => a.from_domain (h.maps hx)⟩,he⟩

theorem param_eq (s : (Space A) _⦋p⦌) (x : simplex p) :
    (realize s).choose x.val = s.val.down.hom (ULift.up (toStandard p x)) := by
  rw [(realize s).choose_spec.2.2]
  simp only [fromStandard_toStandard]

def diagram (A : Atlas M) : Diagram A (Space A) where
  param s := (realize s).choose
  smooth s := (realize s).choose_spec.1
  faces {p} s i := by
    intro x hx
    rw [param_eq _ ⟨x,hx⟩]
    change s.val.down.hom (ULift.up ((toStandard p ⟨x,hx⟩).map i.succAbove)) = _
    rw [(realize s).choose_spec.2.2]
    simp only [fromStandard_face,fromStandard_toStandard,comp_apply]

theorem charted_diagram (A : Atlas M) : (diagram A).Charted :=
  fun s => (realize s).choose_spec.2.1

theorem lift_eq (D : Diagram A Y) (c : D.Charted) (s : Y _⦋p⦌) :
    EqOn ((diagram A).param ((lift D c).app s)) (D.param s) (simplex p) := by
  intro x hx
  refine (param_eq _ ⟨x,hx⟩).trans ?_
  change D.param s (fromStandard p (toStandard p ⟨x,hx⟩)).val = _
  rw [fromStandard_toStandard]

open SimplicialChains SubdivisionUniversal SubcomplexChains

theorem affine_mem {s : (singular M) _⦋p⦌} (hs : s ∈ (charted A).obj _)
    (v : Fin (q+1) → Vertex.{0} p) :
    (evaluation M s).app (Opposite.op ⦋q⦌) v ∈ (charted A).obj _ := by
  let w := fun i => fromStandard p (v i).down
  refine precomp hs (affineMap w) (affineMap_smooth w) (fun _ hx => affineMap_mem w hx) ?_
  intro x
  refine ⟨_,evaluation_apply M s v x,?_⟩
  rw [affineMap_standard w (fromStandard q x.down)]
  simp only [w,toStandard_fromStandard]

theorem evaluation_mem (s : (singular M) _⦋p⦌) (hs : s ∈ (charted A).obj _)
    (k : ℕ) (x : VertexTuples.Chains (Vertex.{0} p) k) :
    pushforward (evaluation M s) k x ∈ chains (charted A) k := by
  apply ANNS.SimplicialCochains.chains_mem_of_generators (VertexTuples.simplicial (Vertex.{0} p)) k
    ((chains (charted A) k).comap (pushforward (evaluation M s) k)) _ x
  intro t
  change pushforward (evaluation M s) k (SimplicialChains.generator _ t) ∈ chains (charted A) k
  rw [pushforward_generator]
  exact generator_subcomplex _ _ _ (affine_mem hs t)

open SingularSubdivision

theorem subdivide (A : Atlas M) (n : ℕ) {x : Chains M n} (h : x ∈ chains (charted A) n) :
    subdivision M n x ∈ chains (charted A) n := by
  rw [← supported_subcomplex] at h
  apply map_supported (singular M) n _ (chains (charted A) n) (subdivision M n) _ h
  intro s hs
  rw [subdivision_generator]
  exact evaluation_mem s hs n _

theorem correct (A : Atlas M) (n : ℕ) {x : Chains M n} (h : x ∈ chains (charted A) n) :
    correction M n x ∈ chains (charted A) (n+1) := by
  rw [← supported_subcomplex] at h
  apply map_supported (singular M) n _ (chains (charted A) (n+1)) (correction M n) _ h
  intro s hs
  rw [correction_generator]
  exact evaluation_mem s hs (n+1) _

variable {I : Type} (A : Atlas M) (U : I → Set M) (ho : ∀ i,IsOpen (U i))
    (hc : ∀ x,∃ i,x ∈ U i)

def small : (Space A).Subcomplex := (SmallSingular.cover M U).preimage (charted A).ι

def data : SubcomplexSubdivision.Data (small A U) :=
  relativeSubdivisionData (charted A) (subdivisionMap M) (fun n _ h => subdivide A n h)
    (subdivisionHomotopy M)
    (by intro n x h; rw [subdivisionHomotopy_component]; exact correct A n h)
    (SmallSingular.cover M U) (fun n _ h => subdivision_preserves M U n h)
    (by intro n x h; rw [subdivisionHomotopy_component]; exact correction_preserves M U n h)
    (fun n s => eventually_small_generator M U ho hc n s.val)

include ho hc in
theorem restrict_bijective (p : ℕ) :
    Bijective (cohomologyPullback ℂ (small A U).ι p) :=
  cohomologyPullback_bijective_of_homology ℂ _ p
    (SubcomplexSubdivision.inclusion_homology_bijective _ (data A U ho hc) p)

/-- A finite shrinking gives labels that work simultaneously for *all*
sets in the refining cover containing the labelled point. -/
theorem star_cover [T2Space M] [CompactSpace M] (B : I → Opens M) (hB : iSup B = ⊤) :
    ∃ (V : M → Set M) (l : M → I), (∀ x, IsOpen (V x)) ∧
      (∀ x, x ∈ V x) ∧ ∀ x y, y ∈ V x → V x ⊆ B (l y) := by
  have hb : (univ : Set M) ⊆ ⋃ i,(B i : Set M) := by
    intro x _
    apply mem_iUnion.mpr
    exact Opens.mem_iSup.mp (by rw [hB]; trivial)
  obtain ⟨W,hw,hc',hs⟩ := ShrinkingCovers.shrink_compact_cover isCompact_univ
    (fun i => (B i : Set M)) (fun i => (B i).isOpen) hb
  obtain ⟨F,hF⟩ := isCompact_univ.elim_finite_subcover W hw hc'
  have he (x : M) : ∃ i : F, x ∈ W i.val := by
    obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp (hF (mem_univ x))
    exact ⟨⟨i,hi⟩,hx⟩
  choose j hj using he
  let piece (x : M) (i : F) : Set M :=
    if x ∈ B i.val then B i.val else (closure (W i.val))ᶜ
  let V (x : M) := ⋂ i : F, piece x i
  refine ⟨V,fun y => (j y).val,fun x => isOpen_iInter_of_finite ?_,?_,?_⟩
  · intro i
    unfold piece
    split_ifs
    · exact (B i.val).isOpen
    · exact isClosed_closure.isOpen_compl
  · intro x
    refine mem_iInter.mpr fun i => ?_
    by_cases h : x ∈ B i.val
    · simp only [piece,ite_eq_left h]; exact h
    · simp only [piece,ite_eq_right h]; exact fun hh => h (hs i.val hh)
  · intro x y hy
    have hx : x ∈ B (j y).val := by
      by_contra h
      have e := mem_iInter.mp hy (j y)
      simp only [piece,ite_eq_right h] at e
      exact e (subset_closure (hj y))
    have t : V x ⊆ piece x (j y) := iInter_subset _ _
    simpa only [piece,ite_eq_left hx] using t

/-- Face compatibility alone places a window inside the image of its parent. -/
theorem window_maps (D : Diagram A Y) (s : Y _⦋p⦌) (W : Set M)
    (hs : MapsTo (D.param s) (simplex p) W) (r : ℕ) (e : r + q ≤ p) :
    MapsTo (D.param (window r e s)) (simplex q) W := by
  induction p generalizing r with
  | zero =>
    have : q = 0 := by omega
    subst q
    have : r = 0 := by omega
    subst r
    rw [window_full]
    exact hs
  | succ p ih =>
    have hf (i : Fin (p+2)) : MapsTo (D.param (Y.δ i s)) (simplex p) W := by
      intro x hx
      rw [D.faces _ _ hx]
      exact hs (face_mem p i hx)
    cases r with
    | zero =>
      by_cases h : q = p+1
      · subst q
        rw [window_full]
        exact hs
      have t := ih (Y.δ (Fin.last (p+1)) s) (hf _) 0 (by omega)
      rw [after_face _ _ (by simp; omega)] at t
      exact t
    | succ r =>
      have t := ih (Y.δ 0 s) (hf _) r (by omega)
      rw [before_face _ _ (by simp)] at t
      exact t

def restricted : Diagram A (small A U : SSet) where
  param s := (diagram A).param s.val
  smooth s := (diagram A).smooth s.val
  faces s i := (diagram A).faces s.val i

theorem restricted_charted : (restricted A U).Charted :=
  fun s => charted_diagram A s.val

theorem subordinate [T2Space M] [CompactSpace M] (B : I → Opens M) (hB : iSup B = ⊤) :
    ∃ (V : M → Set M) (l : (small A V : SSet) _⦋0⦌ → I),
      (∀ x,IsOpen (V x)) ∧ (∀ x,∃ i,x ∈ V i) ∧ (restricted A V).Small B l := by
  obtain ⟨V,L,hv,hx,hl⟩ := star_cover B hB
  let D := restricted A V
  let z := SimplexCurrents.vertex 0 0
  refine ⟨V,fun s => L (D.param s z.val),hv,fun x => ⟨x,hx x⟩,?_⟩
  intro p s i
  obtain ⟨x,h⟩ := (SmallSingular.mem_cover_iff M V _ s.val.val).mp s.property
  have hh : MapsTo (D.param s) (simplex p) (V x) := by
    intro y hy
    change (realize s.val).choose y ∈ _
    rw [param_eq s.val ⟨y,hy⟩]
    exact h _
  exact hh.mono_right (hl x _ (window_maps A D s _ hh i.val (q:=0) (by omega) z.property))

end ChartedSubdivision
end ANNS.ChapterIII.IntersectionCup
