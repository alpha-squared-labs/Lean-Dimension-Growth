/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CurveSystems.Models.FourierCurveSchemeDescent
public import DimensionGrowth.Proofs.Fourier.CurveSystems.Families.FourierCurveGenericLisse
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.MethodeDeLa.PrimeToEllFiltration

/-! The full ordinary affine-line bound for sheaves annihilated by two,
including nonconstructible sheaves, in the coefficient universe of `Claim.fourierSupport`. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth
open EtaleCompactSections Stacks.EtaleCohomology Stacks.ConstantSheaf
open scoped EtaleCompactSections.BoundaryCoefficients
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
local notation "Ab₁" => AddCommGrpCat.{1}
variable {K : Type} [Field K] [IsAlgClosed K] [NeZero (2 : K)]
local notation "X" => Spec (.of (Polynomial K))

/-- Finite binary local systems on a connected open are tested on constant
binary coefficients on its odd-degree finite étale covers. -/
theorem fourierOpen_lisseBinary_of_constantCovers {S U : Scheme.{0}} (j : U ⟶ S)
    [IsOpenImmersion j] [ConnectedSpace U] (G : Sheaf U.smallEtaleTopology Ab₁) (ann : 2 • 𝟙 G = 0)
    (lc : IsFiniteLocallyConstant U.smallEtaleTopology G) (q : ℕ)
    (covers : ∀ {Y : Scheme.{0}} (f : Y ⟶ U) [IsFinite f] [Etale f] (n : ℕ)
      [Stacks.Morphisms.IsFiniteLocallyFreeOfRank f n], Odd n →
      let C := (constantSheaf Y.smallEtaleTopology Ab₁).obj (AddCommGrpCat.of (ULift.{1} (ZMod 2)))
      Subsingleton (Sheaf.H.{1} ((Stacks.EtaleCohomology.extensionByZero.{0,0} j).obj
        ((etaleAbelianDirectImage.{0,0} f).obj C)) q)) :
    Subsingleton (Sheaf.H.{1} ((Stacks.EtaleCohomology.extensionByZero.{0,0} j).obj G) q) := by
  let M := zmodLift G ann
  have hm := isFiniteTypeLocallyConstant_zmodLift G ann (hG := lc)
  obtain ⟨Y,f,n,fin,et,rk,prime,length,fil⟩ := exists_finiteEtale_hasConstantFiltration_of_primeToEll M
    (exists_primeToEll_finiteEtale_relSeries_constantRankOneStep Nat.prime_two M hm)
  have odd := Nat.not_even_iff_odd.mp (mt Even.two_dvd prime)
  have van := fourierOpen_schemeOddDescent j f n _ (nsmul_id_forgetZMod_eq_zero 2 _ M) odd length fil q (covers f n odd)
  let H := Stacks.EtaleCohomology.extensionByZero.{0,0} j ⋙
    Sheaf.functorH.{1} S.smallEtaleTopology q
  let eq := (H.mapIso (forgetZModZmodLiftIso G ann)).addCommGroupIsoToAddEquiv
  exact ⟨fun x y ↦ eq.symm.injective (van.elim _ _)⟩

/-- An arbitrary finite locally constant binary sheaf on a principal open
of the affine line has acyclic extension by zero in degrees at least two. -/
theorem fourierAffineLine_lisseBinaryHigher (D : Polynomial K) (nz : D ≠ 0)
    (G : Sheaf (parameterOpen D).smallEtaleTopology Ab₁) (ann : 2 • 𝟙 G = 0)
    (lc : IsFiniteLocallyConstant (parameterOpen D).smallEtaleTopology G) (d : ℕ) :
    Subsingleton (Sheaf.H.{1} ((Stacks.EtaleCohomology.extensionByZero.{0,0} (parameterInclusion D)).obj G) (d+2)) := by
  have : IsDomain (Localization.Away D) := Localization.Away.isDomain nz
  have : IrreducibleSpace (PrimeSpectrum (Localization.Away D)) := PrimeSpectrum.irreducibleSpace
  have : ConnectedSpace (parameterOpen D) := IrreducibleSpace.connectedSpace (PrimeSpectrum (Localization.Away D))
  exact fourierOpen_lisseBinary_of_constantCovers _ G ann lc (d+2) fun f _ _ n _ _ ↦
    fourierAffineLine_schemeConstantHigher D nz f n 1 d

/-- Binary module sheaves in the coefficient universe of constructible approximation are annihilated by two. -/
theorem fourierBinaryModule_annihilator {S : Scheme.{0}}
    (P : Sheaf S.smallEtaleTopology (ModuleCat.{1} (ULift.{1} (ZMod 2)))) :
    2 • 𝟙 P = 0 := by
  apply (sheafToPresheaf _ _).map_injective
  ext W x
  change (2 : ℕ) • x = 0
  have h : (2 : (ULift.{1} (ZMod 2))) = 0 := ULift.ext (ZMod.natCast_self 2)
  simp only [← Nat.cast_smul_eq_nsmul (ULift.{1} (ZMod 2)), Nat.cast_ofNat, h, zero_smul]

/-- Over an algebraically closed field of characteristic different from two,
every étale abelian sheaf on the polynomial line killed by two is acyclic above degree one. -/
theorem fourierPolynomialLine_binaryBound : FourierAnnihilatorBound (X) 2 1 := by
  apply (fourierAnnihilatorBound_iff_constructibleCritical (X) 2 1 (by decide)).mpr
  intro M hc
  obtain ⟨D,nz,lc⟩ := fourierAffineLine_constructiblePrincipalLisse K M hc
  let B := BigEtaleSite.containing (X)
  let Λ := ULift.{1} (ZMod 2)
  let P := (SmallEtale.sheafEquiv B (X) (BigEtaleSite.contains_containing (X)) (ModuleCat.{1} Λ)).functor.obj M
  let U := sheafCompose (X).smallEtaleTopology (forget₂ (ModuleCat.{1} Λ) Ab₁)
  let F := U.obj P
  let R := etaleRestriction.{0,0} (parameterInclusion D)
  have : U.Additive := U.additive_of_preserves_binary_products
  have : R.Additive := R.additive_of_preserves_binary_products
  have van := fourierAffineLine_lisseBinaryHigher D nz (R.obj F)
    (coefficientAnnihilator_map R (coefficientAnnihilator_map U (fourierBinaryModule_annihilator P))) lc 0
  let e := AddEquiv.ofBijective _ (fourierAffineLine_principalCounit D nz F 0)
  exact ⟨fun x y ↦ e.symm.injective (van.elim _ _)⟩

/-- The corresponding one-variable multivariate polynomial line used in the
affine-space induction has binary cohomological dimension at most one. -/
theorem fourierAffineLine_binaryBound :
    FourierAnnihilatorBound (Spec (.of (MvPolynomial (Fin 1) K))) 2 1 := by
  let e := (MvPolynomial.uniqueAlgEquiv K (Fin 1)).toRingEquiv.toCommRingCatIso
  let f := Spec.map e.inv
  have : IsFinite f := inferInstanceAs (IsFinite (Spec.map e.inv))
  exact (fourierPolynomialLine_binaryBound (K := K)).finite f

/-- The binary-power case of the ordinary affine curve bound, with arbitrary
ramification, singularities, components and coefficient sheaves. -/
theorem fourierAffineCurve_binaryPowerBound {Y : Scheme.{0}} [IsAffine Y] (p : Y ⟶ Spec (.of K))
    [LocallyOfFiniteType p] (dim : topologicalKrullDim Y ≤ 1) (a : ℕ) :
    FourierAnnihilatorBound Y (2^a) 1 :=
  (fourierAffineAnnihilatorBound_of_oneSpace 2 1 fourierAffineLine_binaryBound p dim).pow a

section Principal
variable (k : Type) [Field k] (d : ℕ)
local notation "Rₙ" => MvPolynomial (Fin (d+1)) k
local notation "space" => Spec (.of (Rₙ))
local notation "jₚ" t:arg => Spec.map (CommRingCat.ofHom (algebraMap (Rₙ) (Localization.Away t)))

/-- A single ordinary group for each odd-degree finite étale cover of a
nonempty principal open in affine (d+1)-space. -/
def FourierPrincipalOddCoverCritical : Prop :=
  ∀ (t : Rₙ), t ≠ 0 → ∀ {Y : Scheme.{0}} (f : Y ⟶ Spec (.of (Localization.Away t)))
    [IsFinite f] [Etale f] (n : ℕ) [Stacks.Morphisms.IsFiniteLocallyFreeOfRank f n], Odd n →
    let C := (constantSheaf Y.smallEtaleTopology Ab₁).obj (AddCommGrpCat.of (ULift.{1} (ZMod 2)))
    Subsingleton (Sheaf.H.{1} ((Stacks.EtaleCohomology.extensionByZero.{0,0} (jₚ t)).obj
      ((etaleAbelianDirectImage.{0,0} f).obj C)) (d+2))

/-- A constructible sheaf supplies its own principal open. The preceding
affine bound removes the complement in the critical degree. -/
theorem fourierAffineSpaceBound_of_principalOddCovers
    (previous : FourierAnnihilatorBound (Spec (.of (MvPolynomial (Fin d) k))) 2 d)
    (covers : FourierPrincipalOddCoverCritical k d) : FourierAnnihilatorBound (space) 2 (d+1) := by
  apply (fourierAnnihilatorBound_iff_constructibleCritical (space) 2 (d+1) (by decide)).mpr
  intro N hc
  obtain ⟨t,nz,lc⟩ := fourierAffine_constructiblePrincipalLisse (Rₙ) N hc
  have : IsDomain (Localization.Away t) := Localization.Away.isDomain nz
  let B := BigEtaleSite.containing (space)
  let Λ := ULift.{1} (ZMod 2)
  let P := (SmallEtale.sheafEquiv B (space) (BigEtaleSite.contains_containing (space)) (ModuleCat.{1} Λ)).functor.obj N
  let A := sheafCompose (space).smallEtaleTopology (forget₂ (ModuleCat.{1} Λ) Ab₁)
  let F := A.obj P
  let I := etaleRestriction.{0,0} (jₚ t)
  have : A.Additive := A.additive_of_preserves_binary_products
  have : I.Additive := I.additive_of_preserves_binary_products
  have ann := coefficientAnnihilator_map A (fourierBinaryModule_annihilator P)
  have van := fourierOpen_lisseBinary_of_constantCovers (jₚ t) (I.obj F)
    (coefficientAnnihilator_map I ann) lc (d+2) (covers t nz)
  let e := AddEquiv.ofBijective _ (fourierAffineSpace_denseOpen_counit d 2 previous (jₚ t) F ann (d+1) (by omega))
  exact ⟨fun x y ↦ e.symm.injective (van.elim _ _)⟩
end Principal

/-- For the ordinary affine input of `Claim.fourierSupport` it suffices to use principal opens
and constant binary coefficients on odd finite étale covers. -/
theorem geometricRanks_fourierSupport_of_principalOddCovers (E : EtaleData)
    (ι : EllipticArtinSchreier.Coeff →+* ℂ)
    (fourier : Claim.perverseFourierInput (E.withGeometricRanks ι))
    (covers : ∀ (k : Type) [Field k] [Fintype k], ringChar k ≠ 2 →
      ∀ e, FourierAnnihilatorBound (Spec (.of (MvPolynomial (Fin (e+1)) (Alg k)))) 2 (e+1) →
        FourierPrincipalOddCoverCritical (Alg k) (e+1))
    (top : ∀ (k : Type) [Field k] [Fintype k], ringChar k ≠ 2 →
      ∀ e, FourierFiniteEtaleAffineBinaryBound (Alg k) (e+2)) :
    Claim.fourierSupport (E.withGeometricRanks ι) := by
  apply geometricRanks_fourierSupport_of_affineBinaryBound E ι fourier _ top
  intro k _ _ odd e
  have : NeZero (2 : Alg k) := ⟨by simpa only [map_ofNat] using
    (map_ne_zero (algebraMap k (Alg k))).mpr (Ring.two_ne_zero odd)⟩
  have bound (n : ℕ) : FourierAnnihilatorBound (Spec (.of (MvPolynomial (Fin (n+1)) (Alg k)))) 2 (n+1) := by
    induction n with
    | zero => exact fourierAffineLine_binaryBound
    | succ n ih => exact fourierAffineSpaceBound_of_principalOddCovers (Alg k) (n+1) ih (covers k odd n ih)
  exact bound (e+1)

end DimensionGrowth
