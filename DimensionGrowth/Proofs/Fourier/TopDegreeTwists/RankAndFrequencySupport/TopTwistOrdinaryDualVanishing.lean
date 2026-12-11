/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopDegreeTwists.RankAndFrequencySupport.TopTwistCharacterOnComponent
public import DimensionGrowth.Proofs.Fourier.TopDegreeTwists.RankAndFrequencySupport.TopTwistFourierBound
import all DimensionGrowth.Proofs.Fourier.TopDegreeTwists.RankAndFrequencySupport.TopTwistFourierBound

/-! The ordinary side of top-degree duality in `Claim.topDegreeTwists`. The assertion uses
the sheaf for the original residue-field character on each affine chart
and allows any coefficient embedding used to recover its complex trace. -/
@[expose] public noncomputable section
open Module CategoryTheory AlgebraicGeometry MvPolynomial
open scoped Classical
namespace DimensionGrowth
open ArtinSchreierTwist EllipticArtinSchreier

/-- On integral affine charts in the geometric component function field,
the phase is required to restrict to the prescribed polynomial. The
test involves actual morphisms of small étale sheaves. -/
def topTwistOrdinaryDualZero {k L : Type} [Field k] [Fintype k] [Field L] {n : ℕ}
    (C : Set (Vec (Alg k) n)) (P : Poly (Alg k) n) (ψ : AddChar k L) : Prop :=
  let B := Poly (Alg k) n ⧸ vanishingIdeal (Alg k) C
  ∀ (F A : Type) [Field F] [Algebra (Alg k) F] [Algebra B F] [IsScalarTower (Alg k) B F]
    [IsFractionRing B F] [Algebra k F] [IsScalarTower k (Alg k) F] [CommRing A] [IsDomain A]
    [Algebra k A] (f : A →ₐ[k] F), Function.Injective f →
    ∀ r : A,f r=algebraMap B F (Ideal.Quotient.mk (vanishingIdeal (Alg k) C) P) →
    ∀ (N : ModuleCat.{0} L) (u : characterSheaf r (finiteEtale_fibre k A r).1 ψ ⟶
      (constantSheaf (Spec (.of A)).smallEtaleTopology (ModuleCat L)).obj N),u=0

theorem topTwistOrdinaryDualZero_of_irreducible {k L : Type} [Field k] [Fintype k] [Field L] {n : ℕ}
    (C : Set (Vec (Alg k) n)) (P : Poly (Alg k) n) (ψ : AddChar k L) (nt : ψ≠1)
    (irr : QuadraticCoverPhaseIrreducible (ringChar k) C P) : topTwistOrdinaryDualZero C P ψ := by
  let p := ringChar k
  let : Fact p.Prime := ⟨CharP.char_is_prime k p⟩
  let : CharP k p := ringChar.charP k
  let : Algebra (ZMod p) k := (ZMod.castHom dvd_rfl k).toAlgebra
  intro F A _ _ _ _ _ _ _ _ _ _ f inj r evaluation N u
  apply topTwistCharacter_toConstant_zero (p:=p) f inj r _ ψ nt N u
  intro h nh
  have one : finrank F F≤2 := by simp
  have cert := irr F F one (algebraMap k (Alg k) h) 0 ((map_ne_zero _).mpr nh)
  simpa only [Algebra.algebraMap_self, RingHom.id_apply, map_zero,add_zero,←IsScalarTower.algebraMap_apply,
    evaluation] using cert

/-- Outside the constant-level locus the character sheaf on an integral geometric chart has zero
ordinary dual sections on every top component. The characteristic threshold is independent of the
field, both characters, the parameters, the affine chart and the coefficient module. -/
theorem topTwist_uniformOrdinaryDualZero (b : ℕ) :
    ∃ p₀,∀ (k : Type) [Field k] [Fintype k],p₀<ringChar k →
      ∀ (p n m : ℕ) (T : Twists k p n m),T.size b → ∀ z w (e : ℕ),0<e →
        affineDim (T.domain z)=e → w∉T.levelExceptions e z →
        ∀ C,topComponent (T.domain z) C e → ∀ (L : Type) [Field L] (ψ : AddChar k L),ψ≠1 →
          topTwistOrdinaryDualZero C (T.phasePolynomial z w) ψ := by
  obtain ⟨p₀,large⟩ := fourierPhase_uniformTwists b
  refine ⟨p₀,?_⟩
  intro k _ _ good p n m T size z w e pos dim out C top L _ ψ nt
  apply topTwistOrdinaryDualZero_of_irreducible C _ ψ nt
  exact large k good p n m T size z w e C dim top (fun constant ↦
    out ((T.levelExceptions_iff z w dim pos).mpr ⟨C,top,constant⟩))

/-- Excision and top-degree duality in the reduced target needed by `Claim.topDegreeTwists`:
if on every top component the ordinary dual of the original character
sheaf vanishes on its integral affine charts, the compact top stalk vanishes.
Only rational parameters and the untwisted phase occur. -/
def topTwistCompactTopOfOrdinaryDuals (H : EtaleData) : Prop :=
  ∀ (k : Type) [Field k] [Fintype k] (p n m : ℕ) (T : Twists k p n m) (ψ : AddChar k ℂ),
    ringChar k≠2 → ψ≠1 → T.unit=1 → (∃ b,T.size b) → T.finiteFibres →
    ∀ (z : Vec k p) (w : Vec k m) (e : ℕ),0<e →
      let z' := extendVec (algebraMap k (Alg k)) z
      let w' := extendVec (algebraMap k (Alg k)) w
      affineDim (T.domain z')=e →
      (∀ C,topComponent (T.domain z') C e → ∀ ι : Coeff →+* ℂ,
        topTwistOrdinaryDualZero C (T.phasePolynomial z' w') (twoAdicLift ι ψ)) →
      H.rank T.family ψ (Fin.append z' w') (2*e)=0

/-- The `Claim.topDegreeTwists` estimate follows on the printed route once the compact
cohomological dimension and the passage from ordinary dual sections to
the compact top stalk are supplied. Nontriviality of the character sheaf
and the vanishing of the ordinary dual sections are proved here. -/
theorem topDegreeTwists_of_ordinaryDuals (H : EtaleData) (trace : Claim.traceAndWeights H)
    (betti : Claim.uniformBetti H) (dimension : TwistFibreCohomologicalDimension H)
    (compact : topTwistCompactTopOfOrdinaryDuals H) : Claim.topDegreeTwists := by
  intro b
  obtain ⟨d,complex⟩ := topTwist_levelComplexity b
  obtain ⟨q,kill⟩ := topTwist_uniformOrdinaryDualZero b
  obtain ⟨c,pos,all⟩ := topTwist_trivialBound b
  obtain ⟨M,p₀,save⟩ := topTwist_cutoffTrace H trace betti b
  refine ⟨d,max (max 2 q) p₀,max c (M:ℝ),pos.trans_le (le_max_left ..),?_⟩
  intro k _ _ large p n m T ψ nt unit size finite e posE
  have small := (le_max_left (max 2 q) p₀).trans_lt large
  have odd := ne_of_gt ((le_max_left 2 q).trans_lt small)
  refine ⟨T.levelExceptions e,complex k p n m T size e,fun z dim ↦ T.levelExceptions_codimension size finite z dim posE,?_⟩
  intro z w ι z' dim S
  have qpos : 0≤residueSize k := Nat.cast_nonneg _
  refine ⟨(all k p n m T ψ size unit z w e dim).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (pow_nonneg qpos _)),?_⟩
  intro good
  apply (save k ((le_max_right (max 2 q) p₀).trans_lt large) odd p n m T ψ size nt z w e posE ?_).trans
    (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg qpos _))
  intro i lower _
  rcases lower.eq_or_lt with same | higher
  · subst i
    apply compact k p n m T ψ odd nt unit ⟨b,size⟩ finite z w e posE dim
    intro C top ι
    exact kill k ((le_max_right 2 q).trans_lt small) p n m T size _ _ e posE dim good C top
      Coeff (twoAdicLift ι ψ) (twoAdicLift_ne_one ι nt)
  · exact dimension k p n m T ψ odd nt ⟨b,size⟩ z' _ e dim i higher

end DimensionGrowth
