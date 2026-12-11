/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Curves.Cohomology.EtaleCurveModTwoDegreeEquiv
public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleIntegralParameterCoverCohomology
public import DimensionGrowth.Proofs.EtaleCohomology.CompactSupports.Constructions.EtaleCompactConstantCoefficients
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ParameterProjectiveLineCompactDegree

/-! Degree two on a geometric curve and on an integral finite étale cover
of it, with any finite coefficient field of characteristic two. Both
groups are computed on the compactification of the original base curve. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Polynomial
open scoped Classical
namespace DimensionGrowth.EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {K : Type} [Field K] [IsAlgClosed K] [NeZero (2:K)]
  {U C : Scheme.{0}} [IsIntegral C] (f : C ⟶ Spec (.of K))
  [IsProper f] [SmoothOfRelativeDimension 1 f] (dim : topologicalKrullDim C=1)
  (j : U ⟶ C) [IsOpenImmersion j] [Finite {x : C // x∉Set.range j}]

/-- Coordinates over the prime field compare the compact cohomology of a
constant finite coefficient field with a finite product in every degree. -/
def compactBinaryFieldCoordinates {X Y : Scheme.{0}} (i : X ⟶ Y) [IsOpenImmersion i]
    (S : Type) [Field S] [Finite S] [CharP S 2] [Algebra (ZMod 2) S] (d : ℕ) :
    compactCohomology i ((constantSheaf X.smallEtaleTopology (ModuleCat S)).obj (ModuleCat.of S S)) d ≃+
      (Fin (Module.finrank (ZMod 2) S) → compactCohomology i (constantModTwoModule X) d) := by
  let R := ZMod 2
  let h := algebraMap R S
  let I := Fin (Module.finrank R S)
  let F := constantCompacts i R d
  let M := (ModuleCat.restrictScalars h).obj (ModuleCat.of S S)
  let b := (Module.finBasis R S).equivFun
  let coord : M ≃ₗ[R] (I → R) :=
    { __ := b.toAddEquiv
      map_smul' := fun s x ↦ by
        let y : S := x
        change b (h s * y)=s • b y
        rw [←Algebra.smul_def,b.map_smul] }
  letI : (extensionByZero i R).IsLeftAdjoint := (extensionByZeroAdjunction i).isLeftAdjoint
  letI : PreservesBinaryBiproducts (extensionByZero i R) := preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  letI : (extensionByZero i R).Additive := Functor.additive_of_preservesBinaryBiproducts _
  letI : F.Additive := inferInstanceAs (constantCompacts i R d).Additive
  let v (i : I) := ModuleCat.of R R
  let eq := constantCompactRestriction i h (ModuleCat.of S S) d ≪≫ F.mapIso coord.toModuleIso ≪≫ cohomologyProduct F v
  exact eq.addCommGroupIsoToAddEquiv

/-- With coefficients in a finite field of characteristic two, the degree-two
compact group of the geometric curve is additively isomorphic to the
coefficient field, using its coordinates over the binary field. -/
def geometricCurve_compactBinaryFieldDegree (S : Type) [Field S] [Finite S] [CharP S 2] :
    compactCohomology j ((constantSheaf U.smallEtaleTopology (ModuleCat S)).obj (ModuleCat.of S S)) 2 ≃+ S := by
  letI : Algebra (ZMod 2) S := ZMod.algebra _ _
  exact (compactBinaryFieldCoordinates j S 2).trans ((AddEquiv.piCongrRight fun _ ↦
    geometricCurve_compactDegreeEquiv f dim j).trans (Module.finBasis (ZMod 2) S).equivFun.toAddEquiv.symm)

section DirectImage
local instance {X Y : Scheme.{0}} (g : X ⟶ Y) : MorphismProperty.HasPullbacksAlong (@Etale) g where
  hasPullback _ _ := inferInstance
local instance {X Y : Scheme.{0}} (g : X ⟶ Y) : MorphismProperty.IsStableUnderBaseChangeAlong (@Etale) g where
  of_isPullback := MorphismProperty.IsStableUnderBaseChange.of_isPullback

/-- Direct images for a tower of actual scheme maps compose on the small étale sites. -/
def curveDirectImageComp {V U B : Scheme.{0}} (a : V ⟶ U) (h : U ⟶ B) (S : Type) [CommRing S] :
    etaleModuleDirectImage a S ⋙ etaleModuleDirectImage h S ≅ etaleModuleDirectImage (a ≫ h) S :=
  let e : etaleBaseChange h ⋙ etaleBaseChange a ≅ etaleBaseChange (a ≫ h) :=
    (MorphismProperty.Over.pullbackComp (P:=@Etale) (Q:=⊤) a h).symm
  Functor.sheafPushforwardContinuousComp' e (ModuleCat S) B.smallEtaleTopology U.smallEtaleTopology V.smallEtaleTopology

end DirectImage

variable (D : K[X]) (nz : D≠0)
local notation "c" => parameterCompactification K D
attribute [local instance] finiteCoverNormalization_open
local instance {V : Scheme.{0}} (h : V ⟶ parameterOpen D) [IsFinite h] [Etale h] [IsIntegral V] :
    IsFinite (h ≫ (c).j).fromNormalization := ParameterProjectiveLine.parameterCover_normalization_finite K D h

variable {Y : Scheme.{0}} [IsIntegral Y] (h : Y ⟶ parameterOpen D) [IsFinite h] [Etale h]
local notation "J" => (h ≫ (c).j).toNormalization

omit [NeZero (2:K)] in
include nz in
/-- The compactification of the original finite étale chart has only
finitely many points outside that chart. -/
theorem integralParameterCurve_finiteBoundary : Finite {x : (h ≫ (c).j).normalization // x∉Set.range J} := by
  have : Finite {a : K // a∈D.roots} := Finite.of_injective
    (fun a : {x : K // x∈D.roots} ↦ (⟨a.val,Multiset.mem_toFinset.mpr a.property⟩ : ↥D.roots.toFinset))
    (fun _ _ eq ↦ Subtype.ext (congrArg (fun a : ↥D.roots.toFinset ↦ (a:K)) eq))
  have : Finite {x : (c).Xbar // x∉Set.range (c).j} :=
    Finite.of_surjective _ (boundaryOfRoot_bijective K D nz).surjective
  exact finiteCoverNormalization_finiteBoundary h (c).j

/-- A finite étale integral chart of the parameter line, compactified
by its own relative normalization. -/
def integralParameterCurve_compactBinaryFieldDegree (S : Type) [Field S] [Finite S] [CharP S 2] :
    compactCohomology J ((constantSheaf Y.smallEtaleTopology (ModuleCat S)).obj (ModuleCat.of S S)) 2 ≃+ S := by
  have := integralParameterCurve_finiteBoundary D nz h
  obtain ⟨d,sm⟩ := integralParameterCover_smooth D h
  exact geometricCurve_compactBinaryFieldDegree ((h ≫ (c).j).fromNormalization ≫ (c).p) d J S

variable (V : Y.Etale) [IsFinite V.hom] [IsIntegral V.left]
  {T : Y.Etale} {I : Type} [Fintype I] (sur : Function.Surjective T.hom)
  (sheet : I → (T ⟶ V)) (enum : enumeratesCoverSheets V sheet)
local instance : Etale V.hom := V.prop

/-- Compact Shapiro on the original base chart for the entire tower.
Both finite pushforwards to the parameter line are computed on its two
polynomial charts, including at the ramified boundary. -/
def integralParameterCurve_permutationShapiro (S : Type) [CommRing S] (i : ℕ) :
    compactCohomology J (coverPermutationSheaf S V) i ≃+
      compactCohomology ((V.hom ≫ h) ≫ (c).j).toNormalization
        ((constantSheaf V.left.smallEtaleTopology (ModuleCat S)).obj (ModuleCat.of S S)) i := by
  let L := (constantSheaf V.left.smallEtaleTopology (ModuleCat S)).obj (ModuleCat.of S S)
  let P := coverPermutationSheaf S V
  let push := etaleModuleDirectImage h S
  let e : push.obj P ≅ (etaleModuleDirectImage (V.hom ≫ h) S).obj L :=
    push.mapIso (permutationSchemeDirectImageIso V S sur sheet enum) ≪≫ (curveDirectImageComp V.hom h S).app L
  let H := extensionByZero (c).j S ⋙ sheafCompose (c).Xbar.smallEtaleTopology
    (forget₂ (ModuleCat.{0} S) AddCommGrpCat.{0}) ⋙ Sheaf.functorH.{0} (c).Xbar.smallEtaleTopology i
  exact (normalizationCompactShapiro h (c).j P (integralParameterCover_coverLift D h) i).symm.trans
    (((H.mapIso e).addCommGroupIsoToAddEquiv).trans
      (normalizationCompactShapiro (V:=V.left) (V.hom ≫ h) (c).j L
        (integralParameterCover_coverLift D (U:=V.left) (V.hom ≫ h)) i))

/-- On the chosen base curve the permutation sheaf of any integral
finite étale cover has the same additive top degree as the scalars. -/
def integralParameterCurve_permutationBinaryFieldDegree (S : Type) [Field S] [Finite S] [CharP S 2] :
    compactCohomology J (coverPermutationSheaf S V) 2 ≃+ S :=
  (integralParameterCurve_permutationShapiro D h V sur sheet enum S 2).trans
    (integralParameterCurve_compactBinaryFieldDegree D nz (Y:=V.left) (V.hom ≫ h) S)

end DimensionGrowth.EtaleCompactSections
