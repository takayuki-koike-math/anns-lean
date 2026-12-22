module

public import ANNS.ChapterIII.FaceNeighborhoodBasis
public import ANNS.ChapterIII.FiniteSectionClosure
public import Mathlib.Topology.Homotopy.Lifting

/-! # Continuous sheets on closed simplices for a finite proper map

Covering is required on the restricted spaces only. Distinct sheets over
an open simplex can meet on its boundary. On each subface, agreement at
one interior point forces agreement over that entire closed subface.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

open Set Function Topology ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.Triangulations
namespace FiniteLift
open CWBridge

variable {ι X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {T : Triangulation Y ι} {p : X → Y}

/-- No covering neighborhood in the ambient space is required. -/
def OverFaces (p : X → Y) (T : Triangulation Y ι) : Prop :=
  ∀ s ∈ T.complex.faces, IsCoveringMap ((stratum T s).restrictPreimage p)

def center (T : Triangulation Y ι) (s : T.complex.faces) : Y :=
  T.homeomorph.symm ⟨_,s.val,s.property,barycenter_mem _ (T.complex.isRelLowerSet_faces s.property).1⟩

theorem center_mem (s : T.complex.faces) : center T s ∈ stratum T s.val := by
  have hn := (T.complex.isRelLowerSet_faces s.property).1
  simp only [center,stratum,mem_ofPred_eq,Homeomorph.apply_symm_apply]
  exact ⟨barycenter_mem _ hn,fun _ hi => barycenter_pos hn hi⟩

def SectionOn (p : X → Y) (S : Set Y) (g : Y → X) : Prop :=
  ContinuousOn g S ∧ ∀ y ∈ S, p (g y) = y

theorem SectionOn.mono {S V : Set Y} {g : Y → X} (hg : SectionOn p S g) (h : V ⊆ S) :
    SectionOn p V g := ⟨hg.1.mono h,fun _ hy => hg.2 _ (h hy)⟩

theorem section_on_stratum (h : OverFaces p T) {s : Finset ι} (hs : s ∈ T.complex.faces)
    {x : X} (hx : p x ∈ stratum T s) :
    ∃ g : Y → X, SectionOn p (stratum T s) g ∧ g (p x) = x := by
  obtain ⟨n,⟨e⟩⟩ := stratum_ball hs
  let : ContractibleSpace (Metric.ball (0 : Fin n → ℝ) 1) :=
    (convex_ball _ _).contractibleSpace ⟨0,Metric.mem_ball_self one_pos⟩
  let : LocallyPathConnectedSpace (Metric.ball (0 : Fin n → ℝ) 1) :=
    Metric.isOpen_ball.locallyPathConnectedSpace
  let := e.symm.contractibleSpace
  let := e.locallyPathConnectedSpace
  obtain ⟨q,⟨hq,he⟩,_⟩ := (h _ hs).existsUnique_continuousMap_lifts
    (ContinuousMap.id _) ⟨p x,hx⟩ ⟨x,hx⟩ rfl
  let g := fun y => if hy : y ∈ stratum T s then (q ⟨y,hy⟩).val else x
  refine ⟨g,⟨?_,?_⟩,?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtypeVal.comp q.continuous).congr
      (fun y => (show g y.val = _ from dite_eq_left y.property).symm)
  · intro y hy
    simp only [g,dite_eq_left hy]
    exact congrArg Subtype.val (congrFun he ⟨y,hy⟩)
  simp only [g,dite_eq_left hx,hq]

theorem SectionOn.unique {S : Set Y} {g f : Y → X} (hg : SectionOn p S g)
    (hf : SectionOn p S f) (hc : IsCoveringMap (S.restrictPreimage p))
    (hs : IsPreconnected S) {y : Y} (hy : y ∈ S) (he : g y = f y) : EqOn g f S := by
  let := isPreconnected_iff_preconnectedSpace.mp hs
  let G : S → ↥(p ⁻¹' S) := fun z => ⟨g z.val,show p (g z.val) ∈ S from (hg.2 _ z.property).symm ▸ z.property⟩
  let F : S → ↥(p ⁻¹' S) := fun z => ⟨f z.val,show p (f z.val) ∈ S from (hf.2 _ z.property).symm ▸ z.property⟩
  have hG : Continuous G := (continuousOn_iff_continuous_domRestrict.mp hg.1).subtype_mk _
  have hF : Continuous F := (continuousOn_iff_continuous_domRestrict.mp hf.1).subtype_mk _
  have eq := hc.eq_of_comp_eq hG hF
    (funext fun z => Subtype.ext ((hg.2 _ z.property).trans (hf.2 _ z.property).symm))
    ⟨y,hy⟩ (Subtype.ext he)
  exact fun z hz => congrArg Subtype.val (congrFun eq ⟨z,hz⟩)

/-- Values outside the closed simplex are normalized only to make the type finite. -/
def Sheets (p : X → Y) (T : Triangulation Y ι) (s : T.complex.faces) :=
  {g : Y → X // SectionOn p (patch T s.val) g ∧ ∀ y ∉ patch T s.val, g y = g (center T s)}

variable [T2Space X] [T2Space Y]

theorem unique_on_face (h : OverFaces p T) {s : Finset ι} (hs : s ∈ T.complex.faces)
    {g f : Y → X} (hg : SectionOn p (patch T s) g) (hf : SectionOn p (patch T s) f)
    {y : Y} (hy : y ∈ stratum T s) (he : g y = f y) : EqOn g f (patch T s) := by
  have hsub : stratum T s ⊆ patch T s := fun _ hz => hz.1
  have h₀ := (hg.mono hsub).unique (hf.mono hsub) (h _ hs) (stratum_preconnected hs) hy he
  exact h₀.of_subset_closure hg.1 hf.1 hsub (stratum_closure hs).symm.subset

theorem finite_sheets (h : OverFaces p T) (hf : ∀ y, (p ⁻¹' {y}).Finite)
    (s : T.complex.faces) : Finite (Sheets p T s) := by
  let := (hf (center T s)).to_subtype
  let f : Sheets p T s → ↥(p ⁻¹' {center T s}) :=
    fun g => ⟨g.val (center T s),g.property.1.2 _ (center_mem s).1⟩
  apply Finite.of_injective f
  intro g k he
  have eq : g.val (center T s) = k.val (center T s) := congrArg Subtype.val he
  apply Subtype.ext
  funext y
  by_cases hy : y ∈ patch T s.val
  · exact unique_on_face h s.property g.property.1 k.property.1 (center_mem s) eq hy
  exact (g.property.2 y hy).trans (eq.trans (k.property.2 y hy).symm)

theorem through (hp : IsProperMap p) (hf : ∀ y, (p ⁻¹' {y}).Finite)
    (h : OverFaces p T) (s : T.complex.faces) {x : X} (hx : p x ∈ stratum T s.val) :
    ∃ g : Sheets p T s, g.val (p x) = x := by
  obtain ⟨f,⟨hc,hs⟩,he⟩ := section_on_stratum h s.property hx
  obtain ⟨g,hg,heq,hp'⟩ := extend_finite_section hp hf hc hs (stratum_basis s.property)
  rw [stratum_closure s.property] at hg hp'
  let k := fun y => if y ∈ patch T s.val then g y else g (center T s)
  have eq : EqOn k g (patch T s.val) := fun _ hy => ite_eq_left hy
  refine ⟨⟨k,⟨hg.congr eq,fun y hy => (congrArg p (eq hy)).trans (hp' y hy)⟩,?_⟩,
    (eq hx.1).trans ((heq hx).trans he)⟩
  intro y hy
  exact (ite_eq_right hy).trans (eq (center_mem s).1).symm

end FiniteLift
end ANNS.ChapterIII.Triangulations
