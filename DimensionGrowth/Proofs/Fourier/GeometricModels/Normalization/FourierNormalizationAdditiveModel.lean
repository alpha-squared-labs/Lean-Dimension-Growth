/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.Normalization.FourierNormalizationAdditiveOpen
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.FourierArtinSchreierMarkedPullback

/-! A regular marked model over the smooth parameter for the original
additive torsor, with the source of the integral and its map retained. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial Stacks.ArtinSchreier
namespace DimensionGrowth.Fourier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {S : Type} [CommRing S] [IsDomain S]
local notation "O₀" g:arg => (show (Spec (.of (S[X]))).Opens from PrimeSpectrum.basicOpen g)

/-- The finite additive field and the smooth scalar field may differ:
in the original application the latter is the algebraic closure.
The connectedness assertion applies to the actual restricted torsor. -/
theorem normalizationAdditive_regularModel (k K : Type) [Field k] [Fintype k] [Field K]
    [Algebra k S] [Algebra K S] [Algebra.Smooth K S]
    (G q : S[X]) (mon : q.Monic) (sep : q.Separable) (div : q ∣ G) {n : ℕ} (pow : G ∣ q^n) :
    let c := coverHom k (S[X]) Polynomial.X
    let U := O₀ G
    let E := pullback c U.ι
    ConnectedSpace E ∧ ∃ (P : Scheme.{0}) (_ : IsNoetherian P) (p : P ⟶ Spec (.of S))
      (_ : IsProper p) (D : P.IdealSheafData), normalizationMarkedLineCoordinates p D ∧
      Stacks.Divisors.IsEffectiveCartierDivisor D ∧
      (∀ z : D.subscheme, IsRegularLocalRing (D.subscheme.presheaf.stalk z)) ∧
      ∃ e : E ≅ Scheme.Opens.toScheme (D.support.compl : P.Opens),
        e.hom ≫ Scheme.Opens.ι (D.support.compl : P.Opens) ≫ p =
          pullback.snd c U.ι ≫ U.ι ≫ Spec.algebraMap S (S[X]) := by
  intro c U E
  let g := q.comp (Polynomial.X^Fintype.card k - Polynomial.X : S[X])
  let V := O₀ g
  obtain ⟨gm,gs,_⟩ := additiveParameter_finiteEtaleMarks k G q mon sep div pow
  obtain ⟨a,comp⟩ := normalizationAdditive_openIso k G q div pow
  have : Nonempty V.toScheme := ⟨⟨(⊥ : PrimeSpectrum (S[X])),fun bad ↦ gm.ne_zero (Ideal.mem_bot.mp bad)⟩⟩
  have : IrreducibleSpace (Spec (.of (S[X]))) := inferInstanceAs (IrreducibleSpace (PrimeSpectrum (S[X])))
  have : IrreducibleSpace V.toScheme := V.ι.isOpenEmbedding.irreducibleSpace
  have connected : ConnectedSpace E := a.hom.homeomorph.connectedSpace_iff.mpr (inferInstanceAs (ConnectedSpace V.toScheme))
  obtain ⟨P,noeth,p,proper,D,coords,cart,reg,b,eq⟩ := normalizationSmoothPuncturedLine_model K g gm gs
  exact ⟨connected,P,noeth,p,proper,D,coords,cart,reg,a ≪≫ b,by
    simpa only [Iso.trans_hom,Category.assoc,eq] using comp⟩

end DimensionGrowth.Fourier
