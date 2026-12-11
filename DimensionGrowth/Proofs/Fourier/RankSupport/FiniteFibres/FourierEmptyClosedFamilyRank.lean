/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.RankSupport.FiniteFibres.FourierEmptySectionRanks
public import DimensionGrowth.Proofs.Fourier.GeometricModels.FiniteModels.FourierClosedEquationReduction
import all DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierSectionGraphCompactRanks

/-! Empty equation fibres of a closed family have zero compact rank in every
degree for the actual signed diagram, without a reducedness hypothesis. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology MvPolynomial
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier KummerSign BettiPhaseGraph
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k A : Type} [Field k] [Fintype k] [CommRing A] [Algebra k A] {n : ℕ}
    (φ : A →ₐ[k] Alg k) (I : Ideal (Poly A n)) (F H : Poly A n) [Nontrivial (Poly A n ⧸ I)]
local notation "Ω" => Alg k
local notation "Iφ" => I.map (MvPolynomial.map (σ:=Fin n) φ.toRingHom)
local notation "π" => Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ Spec.algebraMap A (Poly A n)
local notation "p" => Spec.map (CommRingCat.ofHom φ.toRingHom)
local notation "r" => Ideal.Quotient.mk I F
local notation "u" => Ideal.Quotient.mk I H

theorem emptyClosedFamily_signedRank (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (et : Algebra.Etale _ (Cover (u)))
    (J : CompactificationOf (Over.mk (π))) (Jp : CompactificationOf (Over.mk (𝟙 (Spec (.of (Alg k))))))
    (empty : zeroLocus (Alg k) (I.map (MvPolynomial.map φ.toRingHom)) = ∅) (i : ℤ) :
    signedDirectImageSectionRank ι ψ (r) (u) et (π) J (p) (𝟙 _) Jp i = 0 := by
  let R₀ := Poly Ω n ⧸ (Iφ)
  let q := Spec.algebraMap Ω R₀
  have top : (Iφ) = ⊤ := Ideal.radical_eq_top.mp (by rw [←vanishingIdeal_zeroLocus_eq_radical (K:=Ω),empty,MvPolynomial.vanishingIdeal_empty])
  have : Subsingleton R₀ := Ideal.Quotient.subsingleton_iff.mpr top
  have : IsEmpty (Spec (.of R₀)) := inferInstanceAs (IsEmpty (PrimeSpectrum R₀))
  have : LocallyOfFiniteType q := (HasRingHomProperty.Spec_iff (P:=@LocallyOfFiniteType)).mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  have : IsSeparated q := by dsimp [q]; infer_instance
  have : QuasiCompact (q ≫ 𝟙 _) := quasiCompact_of_compactSpace _
  let Jv : CompactificationOf (Over.mk (q ≫ 𝟙 _)) := Nonempty.some IsCofiltered.nonempty
  exact (signedSection_directImageRank (𝟙 _) Jp Jv ι ψ (u) et (r) J (rawClosedFamily_cartesian φ I) i).trans
    (emptyCompactOrderRank ι ψ (q ≫ 𝟙 _) Jv _ i)
end DimensionGrowth.Fourier
