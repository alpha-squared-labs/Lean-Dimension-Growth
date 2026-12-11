/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiSignedArithmeticVanishing
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiArithmeticSectionFlag
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.DeligneGeometricCurveInputs
import DimensionGrowth.Proofs.Fourier.PhaseModels.PolynomialFamilies.FourierPuncturedSurfaceBoundary
import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneLisseCompactZero
import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Characters.DeligneRepresentationCoefficientTower
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.FiniteOverSmooth.AffineSpaceSmooth
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.DimensionZeroWeights

/-! The original signed arithmetic sheaf has no compact sections on a
coordinate principal open of positive dimension. Its top compact group on
a punctured line has rank at most one. Its actual ranks and the geometric
restriction comparisons suffice for the signed Betti estimate. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale
open Stacks.EtaleCohomology
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph
open EllipticArtinSchreier
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k M : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    [Field M] [Fintype M] [Algebra k M]
    (B : BigEtaleSite.{0})
  [adj : ∀ (n : ℕ) (S T : B.Scheme) (f : T ⟶ S),
    ((AlgebraicGeometry.smallEtaleBaseChange B f).sheafPushforwardContinuous
      (ModuleCat.{1} (ZMod (2 ^ (n + 1)))) (SmallEtale.topology B S.obj S.property)
      (SmallEtale.topology B T.obj T.property)).IsRightAdjoint]
  [shV : ∀ (n : ℕ) (T : B.Scheme) (V : SmallEtale B T.obj T.property),
    HasWeakSheafify ((SmallEtale.topology B T.obj T.property).over V) (ModuleCat.{1} (ZMod (2 ^ (n + 1))))]
  [shT : ∀ (n : ℕ) (T : B.Scheme), HasWeakSheafify (SmallEtale.topology B T.obj T.property)
    (ModuleCat.{1} (ZMod (2 ^ (n + 1))))]

variable {d : ℕ} (v : Fin d)
local notation "chart" => signedCoordinateRing M v
local notation "π" => Spec.algebraMap M (chart)
local notation "U" => B.obj (Spec (.of (chart))) (signedCoordinate_small v B)
local notation "Ω" => AlgebraicClosure M
local notation "K" => characterCoefficientField ι ψ
local notation "χ" => (coefficientCharacter ι ψ).compAddMonoidHom (Algebra.trace k M).toAddMonoidHom
local notation "loc" => algebraMap (Poly M d) (chart)
local notation "mu" => loc (MvPolynomial.X v)
local notation "unit" => IsLocalization.Away.algebraMap_isUnit (S:=chart) (MvPolynomial.X v)

omit [Fintype M] in
private theorem coordinateOpen_structure :
    Spec.algebraMap (Poly M d) (chart) ≫ Spec.algebraMap M (Poly M d) = (π) := by
  rw [Spec.algebraMap,Spec.algebraMap,Spec.algebraMap, ← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (IsScalarTower.algebraMap_eq M (Poly M d) (chart)).symm)

local instance : SmoothOfRelativeDimension d (Spec.algebraMap M (signedCoordinateRing M v)) := by
  let i := Spec.algebraMap (Poly M d) (chart)
  let a := Spec.algebraMap M (Poly M d)
  have : IsOpenImmersion i := Scheme.isOpenImmersion_SpecMap_localizationAway (R:=.of (Poly M d)) (MvPolynomial.X v)
  have : SmoothOfRelativeDimension d a := smoothOfRelativeDimension_specMap_C M d
  rw [← coordinateOpen_structure v]
  exact SmoothOfRelativeDimension.etale_comp d i a

omit [Fintype M] in
private theorem coordinateOpen_geometricallyIrreducible :
    IrreducibleSpace ↥(pullback (π) (Stacks.Frobenius.specAlgebraMap M (Ω))) := by
  let y := Stacks.Frobenius.specAlgebraMap M (Ω)
  let i := Spec.algebraMap (Poly M d) (chart)
  let a := Spec.algebraMap M (Poly M d)
  have : IsOpenImmersion i := Scheme.isOpenImmersion_SpecMap_localizationAway (R:=.of (Poly M d)) (MvPolynomial.X v)
  have : IrreducibleSpace ↥(pullback a y) :=
    (Scheme.homeoOfIso (fourierAffineCoordinates_baseChangeIso y d)).irreducibleSpace_iff.mpr inferInstance
  let t := signedCoordinatePoints (M:=M) v M ⟨fun _ ↦ 1,one_ne_zero⟩
  let s := Spec.map (CommRingCat.ofHom t.toRingHom)
  have sect : s ≫ (π) = 𝟙 _ := by
    rw [Spec.algebraMap, ← Spec.map_id]
    exact (Spec.map_comp _ _).symm.trans (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext t.commutes)))
  have : Nonempty ↥(pullback (π) y) := ⟨(pullback.lift (y ≫ s) (𝟙 _) (by simp [sect])) default⟩
  let j : pullback (π) y ⟶ pullback a y := pullback.map _ _ _ _ i (𝟙 _) (𝟙 _)
    (by simpa only [Category.comp_id] using (coordinateOpen_structure (M:=M) v).symm) (by simp)
  exact j.isOpenEmbedding.irreducibleSpace

variable (x : GeometricPoint (Spec (.of (signedCoordinateRing M v))))
  (j : CompactificationOf (Over.mk (Spec.algebraMap M (signedCoordinateRing M v)))) (odd : ringChar M ≠ 2)
local notation "two" => signedCoordinate_two v odd
local instance : IsNoetherian (B.obj (Spec (.of (signedCoordinateRing M v))) (signedCoordinate_small v B)).obj :=
  inferInstanceAs (IsNoetherian (Spec (.of (signedCoordinateRing M v))))
theorem signedCoordinateCompactRank_zero (pos : 0 < d) (f : Poly M d) :
    signedCoordinateCompactRank v B ι ψ x j odd f 0 = 0 := by
  let X := (U)
  let g := (π)
  let y := Stacks.Frobenius.specAlgebraMap M (Ω)
  have : IrreducibleSpace ↥(pullback g y) := coordinateOpen_geometricallyIrreducible v
  have : Nonempty ↥(pullback g y) := IrreducibleSpace.toNonempty
  have nf : ¬ IsProper (pullback.snd g y) := by
    intro proper
    have : IsFinite (pullback.snd g y) := IsFinite.iff_isProper_and_isAffineHom.mpr ⟨proper,inferInstance⟩
    have upper := topologicalKrullDim_le_zero_of_isFinite (pullback.snd g y)
    rw [topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field d (pullback.snd g y)] at upper
    exact (by exact_mod_cast pos : (0:WithBot ℕ∞) < d).not_ge upper
  let τ := signedPhaseRepresentation 2 (loc f) (mu) (unit) (two) (χ) x
  let cont := signedPhaseRepresentation_continuous 2 (loc f) (mu) (unit) (two) (χ) x
  let F := LAdicSheaf.representationSheaf B X x τ cont
  obtain ⟨T,⟨e⟩⟩ := Deligne.representationPadicTower_descends B X 2 x τ cont
  have : QuasiCompact j.immersion := AlgebraicGeometry.quasiCompact_of_noetherianSpace_source (X := X.obj) j.immersion
  have : Subsingleton (Deligne.smallGeometricCompactRational (Ω) g j 2 0 T) :=
    Deligne.lisseSmallGeometricCompactDegreeZero B X 2 F T e (Ω) g j nf
      (LAdicSheaf.representationSheaf_isLisse B X x τ cont)
  have : Subsingleton (LAdicSheaf.rationalGeometricCompactlySupportedCohomology B X 2 g j (Ω) F 0) :=
    (Deligne.lisseGeometricCompactRationalIso B X 2 (Ω) g j 0 F T e).symm.toLinearEquiv.injective.subsingleton
  have z := signedPhase_finrank 2 (loc f) (mu) (unit) (two) (χ) x B (signedCoordinate_small v B) j 0
  rw [Module.finrank_zero_of_subsingleton] at z
  exact (Nat.mul_eq_zero.mp z.symm).resolve_left Module.finrank_pos.ne'

section Curve
variable (w : Fin 1) (z : GeometricPoint (Spec (.of (signedCoordinateRing M w))))
    (jc : CompactificationOf (Over.mk (Spec.algebraMap M (signedCoordinateRing M w))))
theorem signedCoordinateCompactRank_curveTop (f : Poly M 1) :
    signedCoordinateCompactRank w B ι ψ z jc odd f 2 ≤ 1 := by
  let A := signedCoordinateRing M w
  let S := B.obj (Spec (.of A)) (signedCoordinate_small w B)
  let g := Spec.algebraMap M A
  let l := algebraMap (Poly M 1) A
  let u := l (MvPolynomial.X w)
  let hu := IsLocalization.Away.algebraMap_isUnit (R:=Poly M 1) (S:=A) (MvPolynomial.X w)
  let h₂ := signedCoordinate_two w odd
  let p := ringChar M
  let : Fact p.Prime := ⟨CharP.char_is_prime M p⟩
  obtain ⟨a,_,card⟩ := FiniteField.card M p
  let y := Stacks.Frobenius.specAlgebraMap M (Ω)
  have : IrreducibleSpace ↥(pullback g y) := coordinateOpen_geometricallyIrreducible w
  have : ConnectedSpace ↥(pullback g (Spec.map (CommRingCat.ofHom (algebraMap M (Ω))))) :=
    IrreducibleSpace.connectedSpace ↥(pullback g y)
  obtain ⟨t,ht⟩ := exists_etaleFundamentalGroupMap_eq_finiteFieldFrobenius_inv p a card g z (Ω)
  let τ := signedPhaseRepresentation 2 (l f) u hu h₂ (χ) z
  obtain ⟨e,_⟩ := Deligne.geometricCurveTopCoinvariants B S 2 M g jc (Ω) p a card odd.symm
    z τ (signedPhaseRepresentation_continuous 2 (l f) u hu h₂ (χ) z) t ht
  have bound := LinearMap.finrank_le_finrank_of_surjective (Representation.Coinvariants.mk_surjective
    ((matrixRepresentation τ).comp (etaleFundamentalGroupMap g z).toMonoidHom.ker.subtype))
  rw [← e.finrank_eq,signedPhase_finrank 2 (l f) u hu h₂ (χ) z B _ jc 2] at bound
  have scaled : Module.finrank ℚ_[2] (K) * signedCoordinateCompactRank w B ι ψ z jc odd f 2 ≤
      Module.finrank ℚ_[2] (K) * 1 := by simpa [signedCoordinateCompactRank] using bound
  exact Nat.le_of_mul_le_mul_left scaled Module.finrank_pos
end Curve

end DimensionGrowth.BettiPhaseGraph

namespace DimensionGrowth.BettiPhaseGraph
open EllipticArtinSchreier WeilDeformation
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "B" => parameterSite
local instance (n : ℕ) (S T : (B).Scheme) (g : T ⟶ S) :
    ((AlgebraicGeometry.smallEtaleBaseChange (B) g).sheafPushforwardContinuous (ModuleCat.{1} (ZMod (2^(n+1))))
      (SmallEtale.topology (B) S.obj S.property) (SmallEtale.topology (B) T.obj T.property)).IsRightAdjoint :=
  SmallEtale.isRightAdjointPushforward_moduleCat_siteUniverse _ _ _
local instance (n : ℕ) (T : (B).Scheme) (V : SmallEtale (B) T.obj T.property) :
    HasWeakSheafify ((SmallEtale.topology (B) T.obj T.property).over V) (ModuleCat.{1} (ZMod (2^(n+1)))) :=
  SmallEtale.hasWeakSheafifyOver_moduleCat_siteUniverse _ _ _ _

variable {k M : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    [Field M] [Fintype M] [Algebra k M] {d : ℕ}
variable (L : Type) [Field L] [Algebra k L] [Algebra L (Alg k)]

/-- A signed arithmetic flag compares the ordinary restrictions to the compact
groups of the Artin–Schreier–Kummer line on each descended coordinate open. -/
structure SignedArithmeticRestrictions (N D : ℕ) (compact : ℤ → ℕ) where
  rank : ℕ → ℕ → ℕ
  top : ∀ i ≤ N, compact (2*(N:ℤ)-i) = rank N i
  restriction : ∀ d, 0 < d → d < N → ∀ i ≤ d, rank (d+1) i ≤ rank d i
  sectionRanks (d : ℕ) : 0 < d → d ≤ N →
    ∃ (M : IntermediateField L (Alg k)) (_ : FiniteDimensional L M) (_ : Fintype M)
      (P : AffineFlagPhase M d (N-d)) (v : Fin d)
      (x : GeometricPoint (Spec (.of (signedCoordinateRing M v))))
      (j : CompactificationOf (Over.mk (Spec.algebraMap M (signedCoordinateRing M v)))),
        P.phase.totalDegree ≤ D ∧ P.marked = some v ∧
        letI := ((algebraMap L M).comp (algebraMap k L)).toAlgebra
        ∀ odd : ringChar M ≠ 2,
          ∀ i ≤ d, rank d i = signedCoordinateCompactRank v (B) ι ψ x j odd P.restricted ((2*d-i : ℕ) : ℤ)

theorem SignedArithmeticRestrictions.bound {N D : ℕ} {compact : ℤ → ℕ}
    (F : SignedArithmeticRestrictions ι ψ L N D compact) (nt : ψ ≠ 1) (odd : ringChar k ≠ 2)
    (large : D*2 < ringChar k) (pos : 0 < N)
    (amplitude : ∀ q : ℤ, q < N ∨ 2*(N:ℤ) < q → compact q = 0) (ds : Finset ℤ) :
    ∑ q ∈ ds,compact q ≤ 3*(2*(D*2+1))^N := by
  have curve : F.rank 1 0 ≤ 1 := by
    obtain ⟨M,fd,ft,P,v,x,j,_,_,bulk⟩ := F.sectionRanks 1 (by decide) pos
    let := ((algebraMap L M).comp (algebraMap k L)).toAlgebra
    have oddM := (Algebra.ringChar_eq k M) ▸ odd
    rw [bulk oddM 0 (by decide)]
    exact signedCoordinateCompactRank_curveTop ι ψ (B) oddM v x j P.restricted
  apply sectionCompactSum_of_eulerBounds N _ F.rank compact (by omega) pos amplitude F.top curve F.restriction _ ds
  intro d hd le
  obtain ⟨M,fd,ft,P,v,x,j,deg,_,bulk⟩ := F.sectionRanks d hd le
  let := ((algebraMap L M).comp (algebraMap k L)).toAlgebra
  have oddM := (Algebra.ringChar_eq k M) ▸ odd
  have vanish (i : ℕ) (hi : i < d) : signedCoordinateCompactRank v (B) ι ψ x j oddM P.restricted i = 0 :=
    signedCoordinateCompactRank_below v (B) ι ψ x j oddM P.restricted i hi
  rw [sectionEuler_complement d (F.rank d) _ vanish (bulk oddM)]
  let : CharP M (ringChar M) := ringChar.charP M
  let : Fact (ringChar M).Prime := ⟨CharP.char_is_prime M (ringChar M)⟩
  obtain ⟨a,_,card⟩ := FiniteField.card M (ringChar M)
  exact signedCoordinateCompactRank_euler v (B) ι ψ x j _ a card oddM.symm oddM nt hd _ D
    ((Algebra.ringChar_eq k M) ▸ large) (P.restricted_degree.trans deg)

end DimensionGrowth.BettiPhaseGraph
