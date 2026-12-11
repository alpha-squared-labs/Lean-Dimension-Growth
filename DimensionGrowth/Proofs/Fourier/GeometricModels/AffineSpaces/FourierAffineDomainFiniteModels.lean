/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.FiniteModels.FourierFiniteModelCritical

/-! Reduction to constant binary cohomology on finite covers of an affine domain. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth
open EtaleCompactSections Stacks.EtaleCohomology
open scoped EtaleCompactSections.BoundaryCoefficients
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

variable (R : Type) [CommRing R] [IsDomain R]
local notation "X" => Spec (.of R)
local notation "Ab₁" => AddCommGrpCat.{1}
local notation:max "C₂" T:arg => (constantSheaf (Scheme.smallEtaleTopology T) Ab₁).obj (AddCommGrpCat.of (ULift.{1} (ZMod 2)))
local notation "j" t:arg => Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away t)))

/-- If deleting a principal divisor preserves the critical group via extension
by zero, constant binary cohomology on finite surjective models suffices to
bound the cohomology of every abelian sheaf annihilated by two. -/
theorem fourierAffineDomain_binaryBound_of_finiteModels (d : ℕ)
    (restore : ∀ (t : R), t ≠ 0 → ∀ F : Sheaf (X).smallEtaleTopology Ab₁, 2 • 𝟙 F = 0 →
      Function.Bijective (Sheaf.H.map ((extensionByZeroAdj.{0,0} (j t)).counit.app F) (d+1)))
    (models : ∀ {T : Scheme.{0}} (p : T ⟶ (X)) [IsFinite p] [Surjective p], Subsingleton (Sheaf.H.{1} (C₂ T) (d+1))) :
    FourierAnnihilatorBound (X) 2 d := by
  apply (fourierAnnihilatorBound_iff_constructibleCritical (X) 2 d (by decide)).mpr
  intro N hc
  obtain ⟨t,nz,lc⟩ := fourierAffine_constructiblePrincipalLisse R N hc
  have : IsDomain (Localization.Away t) := Localization.Away.isDomain nz
  let T₀ := BigEtaleSite.containing (X)
  let Λ := ULift.{1} (ZMod 2)
  let P := (SmallEtale.sheafEquiv T₀ (X) (BigEtaleSite.contains_containing (X)) (ModuleCat.{1} Λ)).functor.obj N
  let A := sheafCompose (X).smallEtaleTopology (forget₂ (ModuleCat.{1} Λ) Ab₁)
  let F := A.obj P
  let J := etaleRestriction.{0,0} (j t)
  have : A.Additive := A.additive_of_preserves_binary_products
  have : J.Additive := J.additive_of_preserves_binary_products
  have ann := coefficientAnnihilator_map A (fourierBinaryModule_annihilator P)
  have hc₀ := restore t nz F ann
  have e := AddEquiv.ofBijective _ hc₀
  suffices Subsingleton (Sheaf.H.{1} ((Stacks.EtaleCohomology.extensionByZero.{0,0} (j t)).obj (J.obj F)) (d+1)) from
    ⟨fun x y ↦ e.symm.injective (this.elim _ _)⟩
  apply fourierOpen_lisseBinary_of_constantCovers (j t) (J.obj F) (coefficientAnnihilator_map J ann) lc
  intro Y f _ _ n _ odd
  obtain ⟨z,hz⟩ := odd
  obtain ⟨T,p,i,fin,surj,sq⟩ := fourierOpen_finiteModel (j t) f n (by omega)
  let D := etaleAbelianDirectImage.{0,0} p
  have : D.Additive := ⟨rfl⟩
  let H := Stacks.EtaleCohomology.extensionByZero.{0,0} (j t) ⋙ Sheaf.functorH.{1} (X).smallEtaleTopology (d+1)
  let v := (H.mapIso (fourierOpen_finiteModelRestriction sq)).addCommGroupIsoToAddEquiv
  let w := AddEquiv.ofBijective _ (restore t nz (D.obj (C₂ T))
    (coefficientAnnihilator_map D (finiteModelConstant_annihilator T)))
  have h := models p
  exact (v.symm.trans (w.trans (fourierFiniteProjection_cohomology p (C₂ T) (d+1)))).injective.subsingleton
end DimensionGrowth
