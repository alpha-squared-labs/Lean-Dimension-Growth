/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.Normalization.FourierNormalizationPuncturedLine
public import DimensionGrowth.Proofs.Fourier.GeometricModels.Normalization.FourierNormalizationRegularParameter
import StacksFrontier.AlgebraicGeometry.Variety.Smooth.Regular

/-! The concrete marked compactification for the final integral over a
smooth parameter open: all the regularity and chart requirements of
0EYH follow from the parameter algebra and original finite equation. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
namespace DimensionGrowth.Fourier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {S : Type} [CommRing S]
local notation "O₀" g:arg => (show (Spec (.of (S[X]))).Opens from PrimeSpectrum.basicOpen g)

/-- Over a smooth parameter algebra, the principal open of every
monic separable marking admits the original-map presentation needed
for the tame compact direct image, including both 0EYH hypotheses. -/
theorem normalizationSmoothPuncturedLine_model (k : Type) [Field k] [Algebra k S] [Algebra.Smooth k S]
    (g : S[X]) (mon : g.Monic) (sep : g.Separable) :
    ∃ (P : Scheme.{0}) (_ : IsNoetherian P) (p : P ⟶ Spec (.of S)) (_ : IsProper p) (D : P.IdealSheafData),
      normalizationMarkedLineCoordinates p D ∧ Stacks.Divisors.IsEffectiveCartierDivisor D ∧
      (∀ z : D.subscheme, IsRegularLocalRing (D.subscheme.presheaf.stalk z)) ∧
      ∃ e : (O₀ g).toScheme ≅ Scheme.Opens.toScheme (D.support.compl : P.Opens),
        e.hom ≫ Scheme.Opens.ι (D.support.compl : P.Opens) ≫ p=(O₀ g).ι ≫ Spec.algebraMap S (S[X]) := by
  obtain ⟨P,p,proper,D,red,coords,e,comp⟩ := normalizationPuncturedLine_model k g mon sep
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing k S
  have : IsRegularRing S := Algebra.isRegularRing_of_smooth k S
  have : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian p
  have : CompactSpace P := QuasiCompact.compactSpace_of_compactSpace p
  have : IsNoetherian P := ⟨⟩
  obtain ⟨cart,reg⟩ := normalizationMark_regularCartier p D red coords
  exact ⟨P,inferInstance,p,proper,D,coords,cart,reg,e,comp⟩

end DimensionGrowth.Fourier
