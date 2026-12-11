/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.AffineSpaces.FourierAffineCurvePermutation
public import DimensionGrowth.Proofs.Fourier.CurveSystems.Families.FourierCurveFiniteBoundary

/-! On the whole affine line, a coefficient sheaf may acquire arbitrary
stalks at the roots of the discriminant. A finite permutation description
on its principal open suffices for ordinary cohomology above degree one. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth
open EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {K : Type} [Field K] [IsAlgClosed K] [NeZero (2 : K)]
local notation "B" => Spec (.of (Polynomial K))
variable (D : Polynomial K) (nz : D ≠ 0) {V : Scheme.{0}} [IsIntegral V]
    (h : V ⟶ parameterOpen D) [IsFinite h] [Etale h]
local notation "c" => parameterCompactification K D
local notation "j" => parameterInclusion D
local notation "b" => parameterLineChart K
local notation "v" => h ≫ (c).j
local notation "g" => (v).fromNormalization
local notation "Λ" a:arg => ZMod (2^a)
local notation "L" S:arg a:arg => (constantSheaf (Scheme.smallEtaleTopology S) (ModuleCat.{0} (Λ a))).obj (ModuleCat.of (Λ a) (Λ a))

include nz in
/-- The cover need only be finite étale off the roots of the polynomial;
the finite model used in the proof may ramify over every excluded root. -/
theorem fourierAffineLine_densePermutationHigher (a : ℕ)
    (F : Sheaf (B).smallEtaleTopology (ModuleCat.{0} (Λ a)))
    (perm : (etaleModuleOpenRestriction (j) (Λ a)).obj F ≅ (etaleModuleDirectImage h (Λ a)).obj (L V a))
    (d : ℕ) : Subsingleton (Sheaf.H.{0} (underlyingAbelian F) (d+2)) := by
  classical
  have : IsFinite (g) := ParameterProjectiveLine.parameterCover_normalization_finite K D h
  let Y := pullback (g) (b)
  let t := pullback.fst (g) (b)
  let f := pullback.snd (g) (b)
  let outer : IsPullback (v).toNormalization h (g) ((j) ≫ (b)) := finiteCoverNormalization_isPullback h (c).j
  let box := IsPullback.of_hasPullback (g) (b)
  let i := box.lift (v).toNormalization (h ≫ (j)) (by rw [outer.w,Category.assoc])
  have sq : IsPullback i h f (j) := outer.of_right' box
  have : IsOpenImmersion i := MorphismProperty.of_isPullback (P := @IsOpenImmersion) sq.flip inferInstance
  have : Nonempty Y := Nonempty.map i (inferInstance : Nonempty V)
  have : IsIntegral Y := isIntegral_of_isOpenImmersion t
  obtain ⟨o,over⟩ := fourierParameterCover_closedOverInfinity D h
  obtain ⟨dim,sm⟩ := integralParameterCover_smooth D h
  have miss : o.val ∉ Set.range t := by
    rintro ⟨y,hy⟩
    apply (notMem_parameterLineChart_iff K _).mpr rfl
    exact ⟨f y,(congrArg (fun m : Y ⟶ (c).Xbar ↦ m y) box.w.symm).trans ((congrArg (g) hy).trans over)⟩
  have van := fourierOpenCurve_binaryHigher ((g) ≫ (c).p) t dim o miss a d
  let H := Sheaf.functorH.{0} Y.smallEtaleTopology (d+2)
  have scalar := (H.mapIso (constantUnderlyingAbelian (X := Y) (ModuleCat.of (Λ a) (Λ a)))).addCommGroupIsoToAddEquiv
  have : Subsingleton (Sheaf.H.{0} (underlyingAbelian (L Y a)) (d+2)) :=
    ⟨fun x y ↦ scalar.injective (van.elim _ _)⟩
  let G := (etaleModuleDirectImage f (Λ a)).obj (L Y a)
  have : Subsingleton (Sheaf.H.{0} (underlyingAbelian G) (d+2)) :=
    (finiteDirectImageCohomology f (EtaleBaseChange.finite_coverLiftNeighborhoods f) (underlyingAbelian (L Y a)) _).injective.subsingleton
  let compare := (directImageOpenRestriction (R := Λ a) sq.flip).app (L Y a) ≪≫
    (etaleModuleDirectImage h (Λ a)).mapIso (restrictConstantUnitIso (R := Λ a) i)
  have : Finite {a : K // a ∈ D.roots} := Finite.of_injective
    (fun a : {x : K // x ∈ D.roots} ↦ (⟨a.val,Multiset.mem_toFinset.mpr a.property⟩ : ↥D.roots.toFinset))
    (fun _ _ eq ↦ Subtype.ext (congrArg (fun a : ↥D.roots.toFinset ↦ (a : K)) eq))
  have : Finite {x : (c).Xbar // x ∉ Set.range (c).j} :=
    Finite.of_surjective _ (boundaryOfRoot_bijective K D nz).surjective
  let embed (x : {x : B // x ∉ Set.range (j)}) : {x : (c).Xbar // x ∉ Set.range (c).j} :=
    ⟨(b) x.val,fun ⟨y,eq⟩ ↦ x.property ⟨y,(b).isOpenEmbedding.injective eq⟩⟩
  have : Finite {x : B // x ∉ Set.range (j)} :=
    Finite.of_injective embed (by
      intro x y eq
      have same : (embed x).val = (embed y).val := congrArg Subtype.val eq
      exact Subtype.ext ((b).isOpenEmbedding.injective same))
  let p := (b) ≫ (c).p
  let A := extensionByZero (j) (Λ a) ⋙ sheafCompose (B).smallEtaleTopology
    (forget₂ (ModuleCat.{0} (Λ a)) AddCommGrpCat.{0}) ⋙ Sheaf.functorH.{0} (B).smallEtaleTopology (d+2)
  exact ((cofiniteOpen_compactModuleEquiv (j) p F d).symm.trans
    (((A.mapIso (perm ≪≫ compare.symm)).addCommGroupIsoToAddEquiv).trans
      (cofiniteOpen_compactModuleEquiv (j) p G d))).injective.subsingleton

end DimensionGrowth
