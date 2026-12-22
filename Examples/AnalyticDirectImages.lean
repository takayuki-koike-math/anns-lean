import ANNS.ChapterIII.SteinFactorizationExample
import ANNS.ChapterIII.GrauertNormalizationCorollary
import ANNS.ChapterIII.ChowReducedImage
import ANNS.ChapterIII.SteinFactorizationAlgebra

noncomputable section
open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SteinFactorization.DiskExample
open scoped LinearAlgebra.Projectivization


example : IsComplexSpace A.object ∧ IsComplexSpace M.object ∧ IsComplexSpace B.object :=
  spaces

example : PureDim A.object 2 ∧ PureDim M.object 1 ∧ PureDim B.object 1 :=
  dimensions

example : IsProperMap f.val.base ∧ SteinFactorization.IsFactorization f π ν :=
  ⟨example_2_170.1,example_2_170.2.1⟩

example (y : Bool × Tangent.disk) :
    Nonempty ((ℙ ℂ (ANNS.ChapterIII.ComplexTangent.H 2)) ≃ₜ (drop ⁻¹' {y})) :=
  ⟨fiberHomeomorph y⟩

example (U : Opens (Bool × Tangent.disk)) :
    Function.Bijective (π.val.c.app (op U)) :=
  sections U

example : IsIso (SteinFactorization.structureMap π) :=
  factorization.structure_iso

example : Atlas.Ramification.UnramifiedOn M B Prod.snd Set.univ ∧
    Atlas.Ramification.Sheets (Prod.snd : Bool × Tangent.disk → Tangent.disk) Set.univ 2 :=
  ⟨unramified,two_sheets⟩

example (i : Bool) :
    Atlas.morphism (sheet_regular i) ≫ ν = 𝟙 B.object :=
  on_sheet i

end

noncomputable section
open CategoryTheory ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII.Coherence ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open scoped Oka.Transfer

variable {X Y : LocRingSpC} (h : IsComplexSpace X) (r : Reduced X)

example : Coherent (Normalization.sheaf h r) :=
  Normalization.via_grauert h r

example (q : Y ⟶ X) (n : Normalization.IsNormalization h r q) :
    Coherent (Normalization.sheaf h r) :=
  n.coherent_via_direct

example (q : Y ⟶ X) (n : Normalization.IsNormalization h r q)
    {F : SheafOfModules.{0} (structureSheaf Y)} (a : Coherent F) :
    Coherent ((Modules.direct (ThickModel.ringed q)).obj F) :=
  finite_direct_coherent q n.complex h n.finite a

open Normalization in
example :
    letI : (Modules.direct (ThickModel.ringed (ν h r))).Additive := additive_direct (ν h r)
    ((Modules.direct (ThickModel.ringed (ν h r))).rightDerived 0).obj
      (SheafOfModules.unit (structureSheaf (space h r))) ≅ sheaf h r :=
  zerothIso h r

end

noncomputable section
open CategoryTheory TopologicalSpace Set
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open ANNS.ChapterIII.ComplexGeometry.Chow

variable {X : LocRingSpC} {n k : ℕ} (h : IsComplexSpace X) (r : Reduced X)

example : Chow.Projective X ↔ Chow.Algebraic X :=
  projective_iff_algebraic h r

example (f : X ⟶ target n) (hf : ClosedEmbedding.Presentation f) :
    ∃ (m : ℕ) (P : Fin m → Form n), (∀ i, ∃ d, (P i).IsHomogeneous d) ∧
      range f.val.base = zeros P ∧
      ∃ e : X ≅ (vanishing (target n) (zeros P)).object,
        e.hom ≫ (vanishing (target n) (zeros P)).inclusionMap = f := by
  obtain ⟨m,P,d,s,_,_,_,e,t⟩ := algebraic_image h r f ((presentation_iff f).mpr hf)
  exact ⟨m,P,d,s,e,t⟩

example (F : Fin k → Form n) (d : ∀ i, ∃ j, (F i).IsHomogeneous j) :
    Reduced (vanishing (target n) (zeros F)).object ∧
    (vanishing (target n) (zeros F)).support = zeros F :=
  ⟨(reduced_zeros F d).2.2,(reduced_zeros F d).1⟩

example : (vanishing (target n) (zeros (fun _ : Fin 0 ↦ (0 : Form n)))).support = univ := by
  rw [(reduced_zeros _ (fun i ↦ Fin.elim0 i)).1]
  ext p
  constructor
  · exact fun _ ↦ mem_univ _
  · intro _
    induction p using Projectivization.ind with
    | h w hw => exact ⟨w,hw,rfl,fun i ↦ Fin.elim0 i⟩

example : zeros (fun _ : Fin 1 ↦ (1 : Form n)) = ∅ := by
  apply eq_empty_of_forall_notMem
  rintro p ⟨w,hw,_,a⟩
  exact one_ne_zero (by simpa only [map_one] using a 0)

end

noncomputable section
open CategoryTheory TopologicalSpace Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open SteinFactorization

variable {X Y S : LocRingSpC} {f : X ⟶ S} {π : X ⟶ Y} {ν : Y ⟶ S}
    (h : IsFactorization f π ν)

example (x : IsComplexSpace X) (s : IsComplexSpace S) (p : IsProperMap f.val.base) :
    Coherence.Coherent ((Modules.direct (ThickModel.ringed f)).obj
      (SheafOfModules.unit (structureSheaf X))) :=
  SteinFactorization.coherent x s p

example (x : IsComplexSpace X) (s : IsComplexSpace S) (p : IsProperMap f.val.base) :
    ∃ (Z : LocRingSpC) (q : X ⟶ Z) (k : Z ⟶ S),
      IsFactorization f q k ∧ ∃ e : rings k ≅ rings f,
        structureMap k ≫ e.hom = structureMap f := by
  obtain ⟨Z, q, k, t, _, e, _, eq, _⟩ := (factorization_with_algebra x s f p).2
  exact ⟨Z, q, k, t, e, eq⟩

example : structureMap ν ≫ h.algebraIso.hom = structureMap f :=
  h.algebraIso_over

example : structureMap f ≫ h.algebraIso.inv = structureMap ν :=
  h.algebraIso_inv_over

example (U : Opens S.space) (a b : (rings ν).obj.obj (op U)) :
    h.algebraIso.hom.hom.app (op U) (a * b) =
      h.algebraIso.hom.hom.app (op U) a * h.algebraIso.hom.hom.app (op U) b :=
  map_mul (h.algebraIso.hom.hom.app (op U)).hom a b

example (U : Opens S.space) (a : (rings ν).obj.obj (op U)) :
    h.moduleIso.hom.val.app (op U) a = h.algebraIso.hom.hom.app (op U) a :=
  h.moduleIso_app U a

example (U : Opens S.space) (a : (rings ν).obj.obj (op U)) :
    h.algebraIso.hom.hom.app (op U) a =
      (eqToHom (congrArg (fun t : X ⟶ S => (rings t).obj.obj (op U)) h.factor))
        (π.val.c.app (op ((Opens.map ν.val.base).obj U)) a) :=
  h.algebraIso_app U a

end

noncomputable section
open CategoryTheory TopologicalSpace Opposite
open ANNS.ChapterIII.Coherence
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SteinFactorization
open DiskExample

-- The two-sheeted example and the coherent algebra of the factorization use the same maps.
example : structureMap ν ≫ DiskExample.factorization.algebraIso.hom = structureMap f :=
  DiskExample.factorization.algebraIso_over

example (U : Opens B.object.space) (a : (rings ν).obj.obj (op U)) :
    DiskExample.factorization.moduleIso.hom.val.app (op U) a =
      DiskExample.factorization.algebraIso.hom.hom.app (op U) a :=
  DiskExample.factorization.moduleIso_app U a

example : Coherent (functions f) ∧ Coherent (functions ν) := by
  have h := ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SteinFactorization.coherent
    spaces.1 spaces.2.2 example_2_170.1
  exact ⟨h,h.of_iso DiskExample.factorization.moduleIso.symm⟩
end

#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SteinFactorization.DiskExample.labels
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SteinFactorization.DiskExample.P
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SteinFactorization.DiskExample.D
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SteinFactorization.DiskExample.X
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SteinFactorization.DiskExample.Y
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SteinFactorization.DiskExample.L
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SteinFactorization.DiskExample.B
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SteinFactorization.DiskExample.A
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SteinFactorization.DiskExample.M
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SteinFactorization.DiskExample.spaces
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SteinFactorization.DiskExample.dimensions
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SteinFactorization.DiskExample.drop
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SteinFactorization.DiskExample.lift
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SteinFactorization.DiskExample.drop_regular
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SteinFactorization.DiskExample.lift_regular
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SteinFactorization.DiskExample.slice_regular
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SteinFactorization.DiskExample.π
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SteinFactorization.DiskExample.ν
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SteinFactorization.DiskExample.f
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SteinFactorization.DiskExample.factor
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SteinFactorization.DiskExample.lift_drop
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SteinFactorization.DiskExample.drop_lift
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SteinFactorization.DiskExample.compact_line_constant
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SteinFactorization.DiskExample.above
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SteinFactorization.DiskExample.read
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SteinFactorization.DiskExample.read_value
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SteinFactorization.DiskExample.independent
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SteinFactorization.DiskExample.sections
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SteinFactorization.DiskExample.structure_iso
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SteinFactorization.DiskExample.fiber_eq
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SteinFactorization.DiskExample.fiberHomeomorph
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SteinFactorization.DiskExample.connected
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SteinFactorization.DiskExample.onto
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SteinFactorization.DiskExample.proper
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SteinFactorization.DiskExample.two_sheets
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SteinFactorization.DiskExample.finite
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SteinFactorization.DiskExample.projection_proper
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SteinFactorization.DiskExample.trivialization
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SteinFactorization.DiskExample.sheet_regular
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SteinFactorization.DiskExample.unramified
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SteinFactorization.DiskExample.factorization
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SteinFactorization.DiskExample.on_sheet
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SteinFactorization.DiskExample.example_2_170
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.finite_direct_coherent
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Normalization.zerothIso
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Normalization.via_grauert
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Normalization.IsNormalization.coherent_via_direct
#print axioms ANNS.ChapterIII.ComplexGeometry.Chow.ProperEmbedding
#print axioms ANNS.ChapterIII.ComplexGeometry.Chow.presentation_iff
#print axioms ANNS.ChapterIII.ComplexGeometry.Chow.precompose
#print axioms ANNS.ChapterIII.ComplexGeometry.Chow.kernel_eq
#print axioms ANNS.ChapterIII.ComplexGeometry.Chow.identify_image
#print axioms ANNS.ChapterIII.ComplexGeometry.Chow.target
#print axioms ANNS.ChapterIII.ComplexGeometry.Chow.target_complex
#print axioms ANNS.ChapterIII.ComplexGeometry.Chow.mem_zeros
#print axioms ANNS.ChapterIII.ComplexGeometry.Chow.analytic_zeros
#print axioms ANNS.ChapterIII.ComplexGeometry.Chow.reduced_zeros
#print axioms ANNS.ChapterIII.ComplexGeometry.Chow.Projective
#print axioms ANNS.ChapterIII.ComplexGeometry.Chow.Algebraic
#print axioms ANNS.ChapterIII.ComplexGeometry.Chow.algebraic_image
#print axioms ANNS.ChapterIII.ComplexGeometry.Chow.projective_iff_algebraic
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SteinFactorization.rings
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SteinFactorization.functions
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SteinFactorization.IsFactorization.algebraIso
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SteinFactorization.IsFactorization.algebraIso_over
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SteinFactorization.IsFactorization.algebraIso_app
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SteinFactorization.linearMap
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SteinFactorization.linearMap_comp
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SteinFactorization.linearMap_id
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SteinFactorization.linearMap_cancel
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SteinFactorization.IsFactorization.algebraIso_inv_over
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SteinFactorization.IsFactorization.moduleIso
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SteinFactorization.IsFactorization.moduleIso_app
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SteinFactorization.coherent
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SteinFactorization.factorization_with_algebra
