/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.GeometricModels.FiniteModels.FourierReducedSignedGraphRanks
public import DimensionGrowth.Proofs.Fourier.GeometricModels.FiniteModels.FourierClosedEquationReduction

/-! A closed coefficient family computes the shared Fourier rank on any
nonempty geometric polynomial fibre, including nonreduced intersections. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology MvPolynomial
namespace DimensionGrowth.Fourier
open BettiPhaseGraph ConstructiblePhaseModel EllipticArtinSchreier KummerSign
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k A : Type} [Field k] [Fintype k] [CommRing A] [Algebra k A] {n : ℕ}
    (φ : A →ₐ[k] Alg k) (I : Ideal (Poly A n)) (F H : Poly A n) [Nontrivial (Poly A n ⧸ I)]
local notation "Ω" => Alg k
local notation "sp" f:arg => Spec.map (CommRingCat.ofHom f)
local notation "sub" => MvPolynomial.map (σ:=Fin n) φ.toRingHom
local notation "Iφ" => I.map (sub)
local notation "S" => zeroLocus Ω (Iφ)
local notation "D" => fourierComponentRing (S)
local notation "rawR" => Poly Ω n ⧸ (Iφ)
local notation "π" => (sp (Ideal.Quotient.mk I)) ≫ Spec.algebraMap A (Poly A n)
local notation "p" => sp φ.toRingHom
local notation "Jφ" => vanishingIdeal Ω (S)
local notation "r" => Ideal.Quotient.mk I F
local notation "u" => Ideal.Quotient.mk I H

/-- In every positive or zero degree the actual compact signed direct-image
section over a coefficient point has the rank of the prescribed model of
the reduced zero locus. No radical, smoothness, or transversality condition
is imposed on the specialized equations. -/
theorem nonreducedClosedFamily_signedRank (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (et : Algebra.Etale _ (Cover (u)))
    (J : CompactificationOf (Over.mk (π))) (Jp : CompactificationOf (Over.mk (𝟙 (Spec (.of (Alg k))))))
    (odd : ringChar k≠2) (pt : (zeroLocus (Alg k) (I.map (MvPolynomial.map φ.toRingHom))).Nonempty)
    (nz : ∀ x ∈ zeroLocus (Alg k) (I.map (MvPolynomial.map φ.toRingHom)), MvPolynomial.eval x (MvPolynomial.map φ.toRingHom H) ≠ 0) (i : ℕ) :
    let M := polynomialConstructibleModel (k:=k) (S) ((sub) F) (zeroLocus_complexity _) pt
    let U := polynomialConstructibleModel (k:=k) (S) ((sub) H) (zeroLocus_complexity _) pt
    signedDirectImageSectionRank ι ψ (r) (u) et (π) J (p) (𝟙 _) Jp i = Module.finrank Coeff (M.signCompactModule U nz odd ι ψ i) := by
  let M := polynomialConstructibleModel (k:=k) (S) ((sub) F) (zeroLocus_complexity _) pt
  let U := polynomialConstructibleModel (k:=k) (S) ((sub) H) (zeroLocus_complexity _) pt
  let loc := algebraMap (D) U.unitChart
  let e := interiorToUnitInteriorIso M U nz
  have rad : (Iφ).radical = (Jφ) := (vanishingIdeal_zeroLocus_eq_radical (Iφ)).symm
  have closed : zeroLocus Ω (Jφ)=(S) := (zeroLocus_anti_mono (le_vanishingIdeal_zeroLocus (Iφ))).antisymm (zeroLocus_vanishingIdeal_le _)
  let ρ := Ideal.Quotient.factor ((Iφ).le_radical.trans_eq rad)
  let z := sp ρ
  let c := closedSectionRingMap (sub) I (Iφ) rfl
  let a := loc.comp (ρ.comp c)
  let d := M.interiorOpen.ι ≫ z
  have : IsIso M.interiorOpen.ι := closedGraphInterior_isIso M closed
  have : IsClosedImmersion z := IsClosedImmersion.spec_of_surjective _ (Ideal.Quotient.factor_surjective ((Iφ).le_radical.trans_eq rad))
  have : UniversalHomeomorphism z := quotientReduction_universalHomeomorphism (Iφ) (Jφ) rad
  have : IsFinite d := by dsimp [d]; infer_instance
  have : IsClosedImmersion d := by dsimp [d]; infer_instance
  have : UniversalHomeomorphism d := by
    have zs := ((universalHomeomorphism_iff_integral_universallyInjective_surjective z).mp ‹UniversalHomeomorphism z›).2.2
    exact (universalHomeomorphism_iff_integral_universallyInjective_surjective d).mpr
      ⟨inferInstance,inferInstance,⟨zs.1.comp (Scheme.homeoOfIso (asIso M.interiorOpen.ι)).surjective⟩⟩
  have op : IsOpen M.locus := M.locus_eq_univ_of_closed closed ▸ isOpen_univ
  let q := Spec.algebraMap Ω (rawR)
  have : LocallyOfFiniteType q := (HasRingHomProperty.Spec_iff (P:=@LocallyOfFiniteType)).mpr
    (RingHom.finiteType_algebraMap.mpr (inferInstance : Algebra.FiniteType Ω (rawR)))
  have : IsSeparated q := by dsimp [q]; infer_instance
  have coords : d ≫ sp c = (e.hom ≫ U.unitChartInterior.ι) ≫ sp a := by
    have fac := interiorToUnitInteriorIso_fac M U nz
    have decomp : sp a = Spec.algebraMap (D) U.unitChart ≫ z ≫ sp c := by
      change Spec.map _ = Spec.map _ ≫ Spec.map _ ≫ Spec.map _
      rw [←Spec.map_comp,←Spec.map_comp]; rfl
    rw [decomp]
    simpa only [d,Category.assoc] using (congrArg (· ≫ z ≫ sp c) fac).symm
  have geom : e.hom ≫ U.unitChartInterior.ι ≫ Spec.algebraMap Ω U.unitChart = d ≫ q ≫ 𝟙 _ := by
    have toRed : Spec.algebraMap (D) U.unitChart ≫ Spec.algebraMap Ω (D) = Spec.algebraMap Ω U.unitChart := by
      change Spec.map _ ≫ Spec.map _ = Spec.map _
      rw [←Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext (IsScalarTower.algebraMap_eq Ω (D) U.unitChart).symm)
    have toRaw : z ≫ q = Spec.algebraMap Ω (D) := by change Spec.map _ ≫ Spec.map _ = Spec.map _; rw [←Spec.map_comp]; rfl
    rw [←toRed,Category.comp_id]
    simpa only [d,Category.assoc,toRaw] using congrArg (· ≫ Spec.algebraMap Ω (D)) (interiorToUnitInteriorIso_fac M U nz)
  refine signedSectionRank_eq_reducedGraphModule ι ψ (r) (u) et (π) J (p) (rawClosedFamily_cartesian φ I) M U nz odd op a ?_ rfl rfl (𝟙 _) Jp d coords geom i
  intro x
  change loc (Ideal.Quotient.mk (Jφ) ((sub) (C (algebraMap k A x)))) = _
  rw [MvPolynomial.map_C]
  exact (congrArg (fun y : Ω ↦ loc (Ideal.Quotient.mk (Jφ) (C y))) (φ.commutes x)).trans
    (IsScalarTower.algebraMap_apply Ω (D) U.unitChart _).symm

end DimensionGrowth.Fourier
