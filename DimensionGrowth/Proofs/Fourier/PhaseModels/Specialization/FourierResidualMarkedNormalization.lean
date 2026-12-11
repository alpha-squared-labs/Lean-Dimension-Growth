/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierResidualGaloisTame
public import DimensionGrowth.Proofs.Fourier.PhaseModels.PolynomialFamilies.FourierMarkedKummerSmooth
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.TameCovers.RegularDivisorNormalization
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.TameRamification.CodimensionOnePullbackRamification

/-! Stacks 0EYH for the actual monodromy kernel cover. It supplies a
single normalization over the whole marked parameter scheme. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} (D : X.IdealSheafData)
local notation "U₀" => Scheme.Opens.toScheme (D.support.compl : X.Opens)
local notation "j₀" => Scheme.Opens.ι (D.support.compl : X.Opens)
variable [ConnectedSpace (Scheme.Opens.toScheme (D.support.compl : X.Opens))]
  (x : GeometricPoint (Scheme.Opens.toScheme (D.support.compl : X.Opens)))
  (H : EtaleModules.{0,0} (ZMod 2) (Scheme.Opens.toScheme (D.support.compl : X.Opens)))
  (loc : zmodFiniteTypeLocallyConstant 2 (Scheme.Opens.toScheme (D.support.compl : X.Opens)) H)

/-- A finite locally free normalization of the pointed kernel cover,
with the original open recovered by its Cartesian square, and with a
regular effective Cartier marked boundary. The order bound is stated
independently of the ambient characteristic and the character twist. -/
def residualMarkedNormalization [IsLocallyNoetherian X] (N : ℕ) : Prop :=
  ∃ (Y : FiniteEtaleOver (U₀)) (y : (finiteEtaleFiberFunctor x).obj Y),
    let _ : IsFinite Y.hom := Y.prop.1
    let a := Y.hom ≫ (j₀)
    let _ : QuasiSeparated a := by
      change QuasiSeparated (Y.hom ≫ (j₀))
      have : IsFinite Y.hom := Y.prop.1
      have : IsSeparated Y.hom := IsSeparated.of_isAffineHom Y.hom
      have : QuasiSeparated Y.hom := IsSeparated.instQuasiSeparated Y.hom
      exact quasiSeparated_comp Y.hom (j₀)
    let _ : QuasiCompact a := by
      change QuasiCompact (Y.hom ≫ (j₀))
      infer_instance
    let B := (D.comap a.fromNormalization).radical
    PreGaloisCategory.IsGalois Y ∧
      MulAction.stabilizer (EtaleFundamentalGroup (U₀) x) y = (residualBinaryPointAction H loc x).ker ∧
      Nat.card (Aut Y) ∣ N.factorial ∧ Stacks.Morphisms.IsFiniteLocallyFree a.fromNormalization ∧
      IsOpenImmersion a.toNormalization ∧ IsPullback a.toNormalization Y.hom a.fromNormalization (j₀) ∧
      Stacks.Divisors.IsEffectiveCartierDivisor B ∧ (∀ z : B.subscheme, IsRegularLocalRing (B.subscheme.presheaf.stalk z)) ∧
      ∀ z : X, ∃ (A : CommRingCat.{0}) (g : Spec A ⟶ X) (_ : Etale g) (v : Spec A) (_ : g v=z)
        (φ : A) (_ : IsNoetherianRing A) (_ : φ ∈ nonZeroDivisors A) (_ : IsRegularRing (A ⧸ Ideal.span {φ}))
        (gU : Spec (.of (Localization.Away φ)) ⟶ (U₀))
        (_ : IsPullback gU (Spec.algebraMap A (Localization.Away φ)) (j₀) g)
        (n : ℕ) (e : Fin n → ℕ) (_ : ∀ i, 0 < e i ∧ IsUnit (e i : A)),
        ∃ c : pullback a.fromNormalization g ≅ ∐ fun i ↦ Spec (.of (standardTamelyRamifiedAlgebra A φ (e i))),
          c.hom ≫ Sigma.desc (fun i ↦ standardTamelyRamifiedMorphism A φ (e i)) = pullback.snd _ g

/-- For any connected pullback of the relative lisse stratum and any
regular marked divisor in a locally Noetherian compactification, the
size bound on a single original binary stalk suffices for 0EYH. -/
theorem residualMarkedNormalization_of_stalkBound [IsLocallyNoetherian X]
    (k : Type) [Field k] [Fintype k] (base : X ⟶ Spec (.of k))
    (cart : Stacks.Divisors.IsEffectiveCartierDivisor D)
    (reg : ∀ z : D.subscheme, IsRegularLocalRing (D.subscheme.presheaf.stalk z)) (N : ℕ)
    (small : Nat.card (binaryCompactStalk x H) ≤ N) (large : N < ringChar k) :
    residualMarkedNormalization D x H loc N := by
  obtain ⟨Y,y,gal,stab,div,tame⟩ := residualBinary_kernelCover_tame (D.support.compl : X.Opens) k base x H loc (small.trans_lt large)
  have : IsFinite Y.hom := Y.prop.1
  have : Etale Y.hom := Y.prop.2
  have norm := TameCovers.normalization_of_isTamelyRamifiedInCodimensionOne
    (fun S h ↦ Stacks.FundamentalGroup.pulledBackCover_isTamelyRamifiedInCodimensionOne S h) D cart reg Y.hom tame
  have sq := TameCovers.isPullback_toNormalization_ι D Y.hom
  exact ⟨Y,y,gal,stab,div.trans (Nat.factorial_dvd_factorial small),norm.1,
    MorphismProperty.of_isPullback (P:=@IsOpenImmersion) sq.flip inferInstance,sq,norm.2.2.1,norm.2.2.2.1,
    TameCovers.exists_etale_chart_normalization
      (fun S h ↦ Stacks.FundamentalGroup.pulledBackCover_isTamelyRamifiedInCodimensionOne S h) D cart reg Y.hom tame⟩

end DimensionGrowth.Fourier
