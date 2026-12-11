/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.AffineSpaces.FourierAffineLineBinaryBound
public import StacksFrontier.AlgebraicGeometry.FiniteFactorization.ExtendFiniteSurjective
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.BaseChangeHigher.EtaleLocality
public import StacksFrontier.AlgebraicGeometry.FiniteLocallyFreeRank.AlgClosedField

/-! Replacing the extensions by zero in the affine induction by the ordinary
constant cohomology of schemes finite over the whole affine space. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth
open Stacks.EtaleCohomology EtaleCompactSections
open scoped EtaleCompactSections.BoundaryCoefficients
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
local notation "Ab₁" => AddCommGrpCat.{1}
local notation "Λ" => AddCommGrpCat.of (ULift.{1} (ZMod 2))
local notation:max "C₂" S:arg => (constantSheaf (Scheme.smallEtaleTopology S) Ab₁).obj (Λ)

/-- A positive-degree finite locally free cover of a quasi-compact open
has a finite surjective model with the original cover as its cartesian restriction. -/
theorem fourierOpen_finiteModel {S U Y : Scheme.{0}} [CompactSpace S] [QuasiSeparatedSpace S]
    [CompactSpace U] (j : U ⟶ S) [IsOpenImmersion j] (f : Y ⟶ U) [IsFinite f]
    (n : ℕ) [Stacks.Morphisms.IsFiniteLocallyFreeOfRank f n] (pos : n ≠ 0) :
    ∃ (T : Scheme.{0}) (p : T ⟶ S) (i : Y ⟶ T), IsFinite p ∧ Surjective p ∧ IsPullback i f p j := by
  let e := j.isoOpensRange
  have : Surjective f := Stacks.Morphisms.surjective_of_isFiniteLocallyFreeOfRank f n pos
  have compact : IsCompact (j.opensRange : Set S) := isCompact_range j.continuous
  obtain ⟨T,p,fin,surj,a,ha⟩ := Stacks.FiniteFactorization.exists_finite_surjective_extension
    j.opensRange compact (f ≫ e.hom)
  let i := a.inv ≫ pullback.fst p j.opensRange.ι
  refine ⟨T,p,i,fin,surj,(IsPullback.of_hasPullback p j.opensRange.ι).of_iso a (Iso.refl _) e.symm (Iso.refl _)
    (by simp [i]) ?_ (by simp) (by simp [e])⟩
  simpa [Category.assoc] using congrArg (· ≫ e.inv) ha.symm

/-- A cartesian finite model restricts its constant direct image to the
permutation coefficient on the original open. -/
def fourierOpen_finiteModelRestriction {S U Y T : Scheme.{0}}
    {j : U ⟶ S} [IsOpenImmersion j] {p : T ⟶ S} {i : Y ⟶ T} {f : Y ⟶ U} (sq : IsPullback i f p j) :
    (etaleRestriction.{0,0} j).obj ((etaleAbelianDirectImage.{0,0} p).obj (C₂ T)) ≅
      (etaleAbelianDirectImage.{0,0} f).obj (C₂ Y) := by
  have : IsOpenImmersion i := MorphismProperty.of_isPullback (P := @IsOpenImmersion) sq.flip inferInstance
  let base := (etaleRestrictionPushforwardIsoOfIsPullback (A := Ab₁) sq.flip).app (C₂ T)
  let c : (etaleRestriction.{0,0} i).obj (C₂ T) ≅ C₂ Y :=
    (Stacks.Cohomology.DenseSubsiteConstant.constantSheafPushforwardContinuousIso
      Y.smallEtaleTopology T.smallEtaleTopology (Scheme.Etale.smallEtaleCompose i) Ab₁).app (Λ)
  exact base.symm ≪≫ (etaleAbelianDirectImage.{0,0} f).mapIso c

/-- The constant binary sheaf on a finite model is annihilated by two in the upper coefficient universe. -/
theorem finiteModelConstant_annihilator (T : Scheme.{0}) : 2 • 𝟙 (C₂ T) = 0 := by
  have ann : 2 • 𝟙 (Λ) = 0 := by
    ext x
    exact ZModModule.char_nsmul_eq_zero 2 x.down
  let A := constantSheaf T.smallEtaleTopology Ab₁
  have : A.Additive := A.additive_of_preserves_binary_products
  exact coefficientAnnihilator_map A ann

/-- Ordinary constant binary cohomology on finite surjective models over
affine space, tested only one degree above the dimension of the base. -/
def FourierFiniteModelConstantCritical (k : Type) [Field k] (d : ℕ) : Prop :=
  ∀ {T : Scheme.{0}} (p : T ⟶ Spec (.of (MvPolynomial (Fin d) k))) [IsFinite p] [Surjective p],
    Subsingleton (Sheaf.H.{1} (C₂ T) (d+1))

/-- Below the current induction step the closed complement is already
controlled, so the critical group on the open cover is the constant group
of a finite model over the whole affine space. -/
theorem fourierPrincipalOddCovers_of_finiteModelConstant (k : Type) [Field k] (d : ℕ)
    (previous : FourierAnnihilatorBound (Spec (.of (MvPolynomial (Fin d) k))) 2 d)
    (constant : FourierFiniteModelConstantCritical k (d+1)) : FourierPrincipalOddCoverCritical k d := by
  intro t nz Y f _ _ n _ odd
  let R := MvPolynomial (Fin (d+1)) k
  let S := Spec (.of R)
  let U := Spec (.of (Localization.Away t))
  let j : U ⟶ S := Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away t)))
  have : IsDomain (Localization.Away t) := Localization.Away.isDomain nz
  obtain ⟨r,hr⟩ := odd
  obtain ⟨T,p,i,fin,surj,sq⟩ := fourierOpen_finiteModel j f n (by omega)
  let P := etaleAbelianDirectImage.{0,0} p
  have : P.Additive := ⟨rfl⟩
  let F := P.obj (C₂ T)
  let H := Stacks.EtaleCohomology.extensionByZero.{0,0} j ⋙ Sheaf.functorH.{1} S.smallEtaleTopology (d+2)
  let openIso := (H.mapIso (fourierOpen_finiteModelRestriction sq)).addCommGroupIsoToAddEquiv
  let restore := AddEquiv.ofBijective _ (fourierAffineSpace_denseOpen_counit d 2 previous j F
    (coefficientAnnihilator_map P (finiteModelConstant_annihilator T)) (d+1) (by omega))
  let eq := openIso.symm.trans (restore.trans (fourierFiniteProjection_cohomology p (C₂ T) (d+2)))
  have van := constant p
  exact ⟨fun x y ↦ eq.injective (van.elim _ _)⟩

/-- With the preceding dimension known, the affine bound for all binary
sheaves is equivalent to the constant critical group on finite models. -/
theorem fourierAffineBinaryBound_iff_finiteModelConstant (k : Type) [Field k] (d : ℕ)
    (previous : FourierAnnihilatorBound (Spec (.of (MvPolynomial (Fin d) k))) 2 d) :
    FourierAnnihilatorBound (Spec (.of (MvPolynomial (Fin (d+1)) k))) 2 (d+1) ↔
      FourierFiniteModelConstantCritical k (d+1) := by
  constructor
  · intro bound T p _ _
    exact bound.finite p _ (finiteModelConstant_annihilator T) (d+2) (by omega)
  · intro constant
    exact fourierAffineSpaceBound_of_principalOddCovers k d previous
      (fourierPrincipalOddCovers_of_finiteModelConstant k d previous constant)

/-- Over the original geometric fields the ordinary input of `Claim.fourierSupport` now
has constant coefficients on affine finite models in a single degree. -/
theorem geometricRanks_fourierSupport_of_finiteModelConstant (E : EtaleData)
    (ι : EllipticArtinSchreier.Coeff →+* ℂ)
    (fourier : Claim.perverseFourierInput (E.withGeometricRanks ι))
    (constant : ∀ (k : Type) [Field k] [Fintype k], ringChar k ≠ 2 →
      ∀ e, FourierFiniteModelConstantCritical (Alg k) (e+2))
    (top : ∀ (k : Type) [Field k] [Fintype k], ringChar k ≠ 2 →
      ∀ e, FourierFiniteEtaleAffineBinaryBound (Alg k) (e+2)) :
    Claim.fourierSupport (E.withGeometricRanks ι) :=
  geometricRanks_fourierSupport_of_principalOddCovers E ι fourier
    (fun k _ _ odd e previous ↦ fourierPrincipalOddCovers_of_finiteModelConstant (Alg k) (e+1) previous
      (constant k odd e)) top

end DimensionGrowth
