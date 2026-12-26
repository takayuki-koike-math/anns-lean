import ANNS.ChapterIII.PlaneCurveAffine
import ANNS.ChapterIII.FubiniStudyMetric
import Corollary12
import DPApplication
import DPDegreeClass
import DPRealizedCut
import DPKahler
import DPPointBlowup
import DPPositive

/-!
# Nine successive point blow-ups along a smooth plane cubic

ANNS v1.2, Chapter V §6.3, p. 752. Chen–Filip–Sun–Tosatti–Zhang,
Corollary 1.2, arXiv:2609.26716v1.
An independent derivation with Koike–Takakura, arXiv:2612.34962,
Lean supplement 385ebde59ad3ff9e07451fd3d161b7154105a7a5.
Use the pinned dependencies of that supplement, including its ANNS revision.
-/

open CategoryTheory TopologicalSpace Filter Set
open scoped Topology Classical ContDiff ComplexOrder
open ANNS.ChapterII ANNS.ChapterII.Ringed Descent Descent.Frame
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ComplexTangent
open HolBundle HolBundle.Presentation.Hodge
open AnalyticGeometry CurveIndex PointBlowup
open KT3.CI KT3.CI.DP
attribute [local instance] OrderedCech.has_ext CurveIndex.carrierCompact
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8000
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 65536

namespace ANNSExamples.Nine
noncomputable section

open KodairaEmbedding PlaneCurve
attribute [local instance] PlaneCurve.countable PlaneCurve.connects

/-- Start with the given plane curve. At each step blow up any point of the
current strict transform. There is no condition on the earlier centers. -/
inductive Along (f : Equation 3) :
    {X : TopCat.{0}} → (A : Atlas X) → Set X → ℕ → Prop
  | start : Along f (X := ambient) (ProjectiveAtlas.standard 2) f.locus 0
  | step {X : TopCat.{0}} [T2Space X] {A : Atlas X} {Z : Set X} {k : ℕ}
      (h : Along f A Z k) {p : X} (hp : p ∈ Z) (d : PointBlowup.Center A p 1) :
      Along f (X := TopCat.of d.space) d.atlas (Strict.transform d Z) (k+1)

/-- Keep the original abstract curve and its embedding into the current surface.
The ambient line L defines the curve, and M is the restriction of L. -/
structure Model {Y X : TopCat.{0}} (B : Atlas Y) (A : Atlas X) (Z : Set X) where
  L : HolBundle.Object A 1
  M : HolBundle.Object B 1
  cut : Cut ⟨Y,B,M⟩ ⟨X,A,L⟩ 1
  image : Set.range (show Y → X from cut.i.val.base) = Z
  compact : CompactSpace X
  connected : ConnectedSpace X
  metric : ∃ g : Fundamental.Metric cut.large, g.Kahler
  vanish : Subsingleton (Serre.Group A (Line.trivial A).sheaf 1)
  anti : -Line.cl (Tangent.canonical cut.large) = Line.cl L

section
variable {Y X : TopCat.{0}} [T2Space Y] [SecondCountableTopology Y]
    [CompactSpace Y] [ConnectedSpace Y] {B : Atlas Y} {A : Atlas X} {Z : Set X}

/-- The self-intersection of the strict transform after k blow-ups. -/
def AtStage (b : B.Pure 1) (A : Atlas X) (Z : Set X) (k : ℕ) : Prop :=
  ∃ D : Model B A Z, algebraicDegree b (Line.cl D.M) = 9 - (k : ℤ)

theorem AtStage.next [T2Space X] {b : B.Pure 1} {k : ℕ} (h : AtStage b A Z k)
    {p : X} (hp : p ∈ Z) (d : PointBlowup.Center A p 1) :
    AtStage b (X := TopCat.of d.space) d.atlas (Strict.transform d Z) (k+1) := by
  obtain ⟨D,hd⟩ := h
  let : CompactSpace X := D.compact
  let : ConnectedSpace X := D.connected
  have hp' := D.image.symm ▸ hp
  obtain ⟨q,rfl⟩ := hp'
  let T : Stage := ⟨X,A,D.L⟩
  obtain ⟨N,hn,C,he⟩ := Realizes.first D.cut q (d := d) (Realizes.actual (T := T)) b
  let : T2Space d.space := d.separated
  let : CompactSpace d.space := point_compact (V := X) d
  obtain ⟨g,hg⟩ := D.metric
  obtain ⟨g',hg'⟩ := Blow.point_kahler d g hg
  -- Carry vanishing through this blow-up by descending one-forms.
  have hv : Subsingleton (Serre.Group d.atlas (Line.trivial d.atlas).sheaf 1) :=
    (trivial_zero_iff (X := TopCat.of d.space) g' hg').mpr
      (no_new_forms (X := TopCat.of d.space) (Y := X) (d.pure D.cut.large) d.outer.symm
        D.cut.large d.proj le_rfl _ d.regular (fun _ hz => d.lift_outside hz)
        d.proj_outer (point_dense d) ((trivial_zero_iff g hg).mp D.vanish))
  have hi := Strict.range_of_lift d D.cut.closed b C.i he
  have ha := Blow.anticanonical (X := X) d D.cut.large D.L (by rw [one_smul]; exact D.anti)
  rw [Line.dual_class,Line.power_class,one_smul] at ha
  refine ⟨⟨Blow.corrected d D.L,N,C,?_,inferInstance,Strict.up_connected d,
    ⟨g',hg'⟩,hv,ha⟩,?_⟩
  · exact hi.trans (congrArg (Strict.transform d) D.image)
  · change algebraicDegree b (Line.cl N) = _
    rw [hn,map_sub,point_value]
    change algebraicDegree b (Line.cl D.M) - 1 = _
    rw [hd]
    push_cast
    ring

end

theorem plane_class :
    -Line.cl (Tangent.canonical (ProjectiveMetric.pureStd 2)) = (3 : ℕ) • hpClass := by
  rw [canonical_class,hpClass,hyperplane,Line.dual_class,smul_neg]

theorem plane_positive :
    ∃ h : (inverseCanonical (ProjectiveMetric.pureStd 2)).data.Metric, h.IsPositive :=
  anticanonical_positive (X := ambient) (k := 2) (ProjectiveMetric.pureStd 2)
    hyperplane _ (ProjectiveMetric.QuotientLine.isPositive 2) plane_class

variable (f : Equation 3) (hr : Intersection.Reduced f.weil) (hs : f.Nonsingular)

local instance cubicCompact : CompactSpace f.locus := isCompact_iff_compactSpace.mp f.compact

theorem plane_stage [ConnectedSpace f.locus] :
    AtStage (Y := TopCat.of f.locus) (X := ambient) (f.dim hr hs)
      (ProjectiveAtlas.standard 2) f.locus 0 := by
  let i := f.incl hr hs
  let b := f.dim hr hs
  let bx := ProjectiveMetric.pureStd 2
  have hi : ClosedEmbedding.Presentation i :=
    Up.closed_immersion i (f.submanifold hr hs).immersion
      (continuous_subtypeVal.isClosedEmbedding Subtype.val_injective)
  let L := Hypersurface.divisorLine (X := ambient) (Y := TopCat.of f.locus)
    (q := 0) hi bx b
  let M := L.data.pullObject (f.submanifold hr hs).inclusion
  let T : Stage := ⟨ambient,ProjectiveAtlas.standard 2,L⟩
  let S : Stage := ⟨TopCat.of f.locus,f.riemann hr hs,M⟩
  let C : Cut S T 1 := ⟨i,hi,inferInstance,inferInstance,b,bx,
    Hypersurface.canonicalSection (X := ambient) (Y := TopCat.of f.locus) (q := 0) hi bx b,
    Hypersurface.canonical_transverse (X := ambient) (Y := TopCat.of f.locus) (q := 0) hi bx b,
    Hypersurface.canonical_noOtherZeros (X := ambient) (Y := TopCat.of f.locus) (q := 0) hi bx b,
    Adjunction.pull_class (X := ambient) (Y := TopCat.of f.locus) L (f.submanifold hr hs).inclusion⟩
  have him : Set.range (show f.locus → Plane from C.i.val.base) = f.locus :=
    Subtype.range_coe
  -- The divisor of the reduced cubic is the single prime cut out by C.
  have he : Degree.divisor C = f.weil := by
    have eq : Degree.prime C = f.prime (by decide) :=
      Subtype.ext (him.trans (f.locus_eq hs (f.active_prime (by decide))))
    exact (congrArg Principal.single eq).trans
      (f.single_eq hs hr (f.active_prime (by decide))).symm
  have hl : Line.cl L = (3 : ℕ) • hpClass := by
    have e := Degree.divisor_class C
    rw [he] at e
    exact e.trans f.line_class
  obtain ⟨m,hm⟩ := plane_positive
  refine ⟨⟨L,M,C,him,inferInstance,PlaneCurve.connects,
    kahler_of_positive (X := ambient) bx _ m hm,
    anticanonical_vanish (X := ambient) bx m hm,plane_class.trans hl.symm⟩,?_⟩
  change algebraicDegree b (Line.cl M) = _
  have hr' : Intersection.restrictLine i (Line.cl L) = Line.cl M := C.line
  rw [← hr',hl,map_nsmul,map_nsmul]
  have hd : algebraicDegree b (Intersection.restrictLine i hpClass) = 3 :=
    f.degree_locus (by decide) hr hs
  rw [hd]
  norm_num

/-- H¹ on both the original plane and the final surface vanishes. Their
linear comparison is then unique, as in the supplement's Modification.input. -/
def comparison (T : Stage)
    (h : Subsingleton (Serre.Group T.A (Line.trivial T.A).sheaf 1)) :
    BlowupInput T 2 := by
  let m := plane_positive.choose
  have hm := plane_positive.choose_spec
  let bx := ProjectiveMetric.pureStd 2
  have h₀ := anticanonical_vanish (X := ambient) bx m hm
  exact ⟨ambient,inferInstance,inferInstance,ProjectiveAtlas.standard 2,bx,m,hm,
    LinearEquiv.ofBijective (0 : Serre.Group (ProjectiveAtlas.standard 2)
      (Line.trivial (ProjectiveAtlas.standard 2)).sheaf 1 →ₗ[ℂ]
      Serre.Group T.A (Line.trivial T.A).sheaf 1)
      ⟨fun _ _ _ => h₀.elim _ _,fun _ => ⟨0,h.elim _ _⟩⟩⟩

section
variable {Y X : TopCat.{0}} [T2Space Y] [SecondCountableTopology Y]
    [CompactSpace Y] [ConnectedSpace Y] {B : Atlas Y} {A : Atlas X} {Z : Set X}

/-- Use the length-one flag of the actual strict transform. -/
theorem AtStage.metric {b : B.Pure 1} (h : AtStage b A Z 9) (hg : genus B = 1)
    (bx : A.Pure 2) :
    ∃ g : (inverseCanonical bx).data.Metric,
      (∀ x, (centralCurvature g bx x).PosSemidef) ∧
      ∃ U : Opens X, Z ⊆ U ∧ ∀ x ∈ U, centralCurvature g bx x = 0 := by
  obtain ⟨D,hd⟩ := h
  have hz : algebraicDegree b (Line.cl D.M) = 0 := hd.trans (by norm_num)
  let S : Stage := ⟨Y,B,D.M⟩
  let T : Stage := ⟨X,A,D.L⟩
  let levels (k : ℕ) := if k = 0 then S else T
  let cuts : ∀ k, k < 1 → Cut (levels k) (levels (k+1)) (k+1) := by
    intro k hk
    have : k = 0 := by omega
    subst k
    exact D.cut
  let F := Flag.ofCuts levels cuts
  have curve_eq : F.curve = D.cut.i := by
    change (𝟙 B.object) ≫ D.cut.i = D.cut.i
    exact Category.id_comp _
  let : T2Space (F.level 0).X := inferInstanceAs (T2Space Y)
  let : CompactSpace (F.level 0).X := inferInstanceAs (CompactSpace Y)
  let : ConnectedSpace (F.level 0).X := inferInstanceAs (ConnectedSpace Y)
  let : SecondCountableTopology (F.level 0).X := inferInstanceAs (SecondCountableTopology Y)
  let : T2Space (F.level 1).X := D.cut.t2
  let : CompactSpace (F.level 1).X := D.compact
  let : ConnectedSpace (F.level 1).X := D.connected
  let : SecondCountableTopology (F.level 1).X := D.cut.countable
  let s : Fin 1 → sec (F.level 1).L.sheaf ⊤ := fun _ => D.cut.definingSection
  have tr : IsTransverse (n := 1) (r := 1) F.curve bx s := by
    rw [curve_eq]
    exact D.cut.simple
  have no : NoOtherZeros F.curve s := by
    rw [curve_eq]
    exact D.cut.zeros
  let inputs : ∀ k, k < 1 → BlowupInput (F.level (k+1)) (k+2) := by
    intro k hk
    have : k = 0 := by omega
    subst k
    exact comparison T D.vanish
  have ha : Line.cl (inverseCanonical bx) = Line.cl (Line.power (F.level 1).L 1) := by
    unfold inverseCanonical
    rw [Line.dual_class,Line.power_class,one_smul]
    exact D.anti
  obtain ⟨g,hg'⟩ := D.metric
  obtain ⟨m,hm,U,hu,hU⟩ := F.metric_of_flag (r := 0) b bx (s := s)
    (Flag.ofCuts_compatible levels cuts) tr no hg hz inputs g hg' ha
  refine ⟨m,hm,U,?_,hU⟩
  rw [curve_eq] at hu
  rw [← D.image]
  rintro _ ⟨p,rfl⟩
  exact hu p

end

variable {X : TopCat.{0}} {A : Atlas X} {Z : Set X}

theorem Along.model [ConnectedSpace f.locus] {k : ℕ} (h : Along f A Z k) :
    AtStage (Y := TopCat.of f.locus) (f.dim hr hs) A Z k := by
  induction h with
  | start => exact plane_stage f hr hs
  | step _ hp d ih => exact ih.next hp d

/-- Dimension two is automatic at each stage, independently of the cubic. -/
theorem Along.pure {k : ℕ} {f : Equation 3} (h : Along f A Z k) : A.Pure 2 := by
  induction h with
  | start => exact ProjectiveMetric.pureStd 2
  | step _ _ d ih => exact d.pure ih

/-- Every prescribed length can be realized. -/
theorem exists_along (hf : f.Simple) (k : ℕ) :
    ∃ (X : TopCat.{0}) (A : Atlas X) (Z : Set X), Along f A Z k := by
  induction k with
  | zero => exact ⟨ambient,ProjectiveAtlas.standard 2,f.locus,Along.start⟩
  | succ k ih =>
    obtain ⟨X,A,Z,h⟩ := ih
    have hs' := f.simple_smooth hf
    let : ConnectedSpace f.locus := isConnected_iff_connectedSpace.mp (f.connected (by decide) hs')
    obtain ⟨D,_⟩ := Along.model f (f.simple_reduced hf) hs' h
    let : T2Space X := D.cut.t2
    let q : f.locus := Classical.arbitrary _
    let p : X := D.cut.i.val.base q
    have hp : p ∈ Z := by
      rw [← D.image]
      exact ⟨q,rfl⟩
    let d : PointBlowup.Center A p 1 := PointBlowup.Center.choose (h.pure p)
    exact ⟨TopCat.of d.space,d.atlas,Strict.transform d Z,Along.step h hp d⟩

/-- ANNS §V.6.3, p. 752. Semipositivity for nine successive centers on a
smooth plane cubic, allowing infinitely near centers. -/
theorem nine_point_semipositive (hf : f.Simple) (h : Along f A Z 9) :
    ∃ g : (inverseCanonical h.pure).data.Metric,
      (∀ x, (centralCurvature g h.pure x).PosSemidef) ∧
      ∃ U : Opens X, Z ⊆ U ∧ ∀ x ∈ U, centralCurvature g h.pure x = 0 := by
  have h₁ := f.simple_reduced hf
  have h₂ := f.simple_smooth hf
  let : ConnectedSpace f.locus := isConnected_iff_connectedSpace.mp (f.connected (by decide) h₂)
  exact (Along.model f h₁ h₂ h).metric (f.genus_3 h₁ h₂) h.pure

#check nine_point_semipositive
#print axioms AtStage.next
#print axioms plane_stage
#print axioms AtStage.metric
#print axioms Along.model
#print axioms Along.pure
#print axioms exists_along
#print axioms nine_point_semipositive

end
end ANNSExamples.Nine
