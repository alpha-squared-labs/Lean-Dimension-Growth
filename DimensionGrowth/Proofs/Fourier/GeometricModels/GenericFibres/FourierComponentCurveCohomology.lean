/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.FourierTwistFullTorsor
public import DimensionGrowth.Proofs.Fourier.TopDegreeTwists.RankAndFrequencySupport.TopTwistOrdinaryDualVanishing
public import DimensionGrowth.Proofs.Fourier.TopDegreeTwists.RankAndFrequencySupport.TopTwistHigherGenericUnits

/-! The full additive cover on the geometric top components of the original
Fourier family. On a curve chart finite étale over a punctured parameter line
the actual finite character sheaf has zero compact second cohomology. The
specialized binary tower vanishes in every degree at least two. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial MvPolynomial
open scoped Classical
namespace DimensionGrowth
open EtaleCompactSections ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients EllipticArtinSchreier
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] finiteCoverNormalization_open

abbrev fourierComponentRing {k : Type} [Field k] {n : ℕ} (C : Set (Vec k n)) :=
  Poly k n ⧸ vanishingIdeal k C

/-- Test the original q-sheeted cover on affine models inside the function
field of a top component or a quadratic extension of that field. -/
def FourierComponentIntegralCover {k : Type} [Field k] [Fintype k] {n : ℕ}
    (C : Set (Vec (Alg k) n)) (P : Poly (Alg k) n) : Prop :=
  let B := fourierComponentRing C
  ∀ (F E : Type) [Field F] [Algebra (Alg k) F] [Algebra B F] [IsScalarTower (Alg k) B F]
    [IsFractionRing B F] [Field E] [Algebra F E] [FiniteDimensional F E],
    Module.finrank F E ≤ 2 → ∀ (A : Type) [CommRing A] [IsDomain A] (i : A →+* E),
    Function.Injective i → ∀ r : A,
      i r = algebraMap F E (algebraMap B F (Ideal.Quotient.mk (vanishingIdeal (Alg k) C) P)) →
        IsDomain (Cover k r)

theorem QuadraticCoverPhaseIrreducible.integralCover {k : Type} [Field k] [Fintype k] {n : ℕ}
    {C : Set (Vec (Alg k) n)} {P : Poly (Alg k) n} (h : QuadraticCoverPhaseIrreducible (ringChar k) C P) :
    FourierComponentIntegralCover C P := by
  let p := ringChar k
  let : Fact p.Prime := ⟨CharP.char_is_prime k p⟩
  let : CharP k p := ringChar.charP k
  let : Algebra (ZMod p) k := (ZMod.castHom dvd_rfl k).toAlgebra
  intro F E _ _ _ _ _ _ _ _ deg A _ _ i inj r hr
  let : Algebra k F := ((algebraMap (Alg k) F).comp (algebraMap k (Alg k))).toAlgebra
  let : Algebra k E := ((algebraMap F E).comp (algebraMap k F)).toAlgebra
  apply topTwist_chartCover_isDomain (p := p) i inj r
  intro a ha
  have irr := h F E deg (algebraMap k (Alg k) a) 0 ((_root_.map_ne_zero _).mpr ha)
  have scalar : algebraMap k E a = algebraMap F E (algebraMap (Alg k) F (algebraMap k (Alg k) a)) := rfl
  simpa only [p,scalar,hr,map_zero,add_zero,map_mul] using irr

/-- The bound is uniform in the base point and the original geometric frequency outside the
constant-level locus. -/
theorem fourier_uniformComponentIntegralCover (b : ℕ) :
    ∃ p₀, ∀ (k : Type) [Field k] [Fintype k], p₀ < ringChar k →
      ∀ (p n m : ℕ) (T : Twists k p n m), T.size b → ∀ z w (e : ℕ), 0 < e →
        affineDim (T.domain z) = e → w ∉ T.levelExceptions e z →
        ∀ C, topComponent (T.domain z) C e → FourierComponentIntegralCover C (T.phasePolynomial z w) := by
  obtain ⟨p₀,all⟩ := fourierPhase_uniformTwists b
  refine ⟨p₀,?_⟩
  intro k _ _ high p n m T size z w e pos dim out C top
  apply (all k high p n m T size z w e C dim top ?_).integralCover
  exact fun constant ↦ out ((T.levelExceptions_iff z w dim pos).mpr ⟨C,top,constant⟩)

variable {k K A : Type} [Field k] [Fintype k] [Field K] [IsAlgClosed K] [NeZero (2:K)]
  [CommRing A] [IsDomain A] [Algebra k A] (r : A) (D : K[X]) (nz : D ≠ 0)
  (g : Spec (.of A) ⟶ parameterOpen D) [IsFinite g] [Etale g]
local notation "j" => (g ≫ (parameterCompactification K D).j).toNormalization

include nz in
/-- In all degrees at least three the finite character summand is a retract
of the permutation sheaf. On the full integral cover its constant binary
coordinates vanish by comparison with the proper normalization. -/
theorem fourierCurve_finite_vanish_ge_three [IsDomain (Cover k r)] (odd : ringChar k ≠ 2)
    (L : Type) [Field L] [Finite L] [CharP L 2] (ψ : AddChar k L) (d : ℕ) :
    Subsingleton (compactCohomology j (characterSheaf r (finiteEtale_fibre k A r).1 ψ) (d+3)) := by
  let : Algebra (ZMod 2) L := ZMod.algebra _ _
  have parity : (Fintype.card k : ZMod 2) = 1 := (ZMod.natCast_mod (Fintype.card k) 2).symm.trans
    (by rw [FiniteField.odd_card_of_char_ne_two odd]; rfl)
  have card : (Fintype.card k : L) = 1 := by
    simpa only [map_natCast,map_one] using congrArg (algebraMap (ZMod 2) L) parity
  let et := (finiteEtale_fibre k A r).1
  let Z := siteObject k r et
  let b := (finiteEtale_fibre k A r).2.some
  let : Module.Finite A (Cover k r) := Module.Finite.of_basis b
  have : IsFinite Z.hom := (IsFinite.SpecMap_iff (CommRingCat.ofHom (algebraMap A (Cover k r)))).mpr
    (RingHom.finite_algebraMap.mpr inferInstance)
  have : Etale Z.hom := Z.prop
  have : IsIntegral Z.left := inferInstanceAs (IsIntegral (Spec (.of (Cover k r))))
  let h : Z.left ⟶ parameterOpen D := Z.hom ≫ g
  have : IsFinite h := inferInstanceAs (IsFinite (Z.hom ≫ g))
  have : Etale h := inferInstanceAs (Etale (Z.hom ≫ g))
  let u := h ≫ (parameterCompactification K D).j
  let J := u.toNormalization
  let f := u.fromNormalization ≫ (parameterCompactification K D).p
  have : IsFinite u.fromNormalization := ParameterProjectiveLine.parameterCover_normalization_finite K D h
  have : Finite {x : u.normalization // x ∉ Set.range J} := integralParameterCurve_finiteBoundary D nz (Y := Z.left) h
  have proper := properCover_binary_H_ge_three (k := k) r D g d 1
  have binary : Subsingleton (compactCohomology J (constantModTwoModule Z.left) (d+3)) :=
    (compactConstantCohomology_finiteBoundary J f (ModuleCat.of (ZMod 2) (ZMod 2)) (d+1)).injective.subsingleton
  obtain ⟨T,_,sur,sheet,enum⟩ := finiteEtaleBasisSheets et b
  let coords := (integralParameterCurve_permutationShapiro D g Z sur sheet enum L (d+3)).trans
    (compactBinaryFieldCoordinates J L (d+3))
  let retract := binaryFieldCharacterRetract r ψ card
  apply subsingleton_of_forall_eq 0
  intro x
  have zero : compactEvaluation j retract.i (d+3) x = 0 :=
    coords.injective (Subsingleton.elim _ _)
  calc x = compactEvaluation j retract.r (d+3) (compactEvaluation j retract.i (d+3) x) := by
         rw [← compactEvaluation_comp_apply,retract.retract,compactEvaluation_id_apply]
       _ = 0 := by rw [zero,map_zero]

include nz in
/-- On any such integral curve chart, only degrees zero and one can
contribute to the specialized tower of a nontrivial residue-field character. -/
theorem fourierCurve_adic_vanish_ge_two [IsDomain (Cover k r)] (odd : ringChar k ≠ 2)
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (nt : ψ ≠ 1) (d : ℕ) :
    IsZero ((ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)).obj
      (limit (topTwistAdicDiagram (k := k) r j (d+2)))) := by
  cases d with
  | zero => exact topTwistCurve_adicSecond_vanish r D nz g odd ι ψ nt
  | succ d =>
    apply topTwistCurve_adicHigher_of_proper r D nz g (d+1) _ ι ψ
    exact fun n ↦ properCover_binary_H_ge_three r D g d n

end DimensionGrowth
