/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.RankSupport.FiniteFibres.FourierFibreProjectionCharts
public import DimensionGrowth.Proofs.Fourier.GeometricModels.AffineSpaces.FourierAffineCurveCharacter
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

/-! On any line parallel to the marked coordinate, each generic branch has
degree strictly less than the residue characteristic. The simple pole of the
coordinate forces full additive monodromy on every such branch. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory Polynomial
open scoped TensorProduct WithZero
namespace DimensionGrowth
open ArtinSchreierTwist EtaleCompactSections

/-- Every prime of a finite fibre algebra over a field yields an actual residue
field extension of degree at most the rank of the full fibre. -/
theorem finiteFibre_residueDegree {L V : Type} [Field L] [CommRing V] [Algebra L V]
    [Module.Finite L V] (Q : PrimeSpectrum V) :
    Module.Finite L Q.asIdeal.ResidueField ∧ Module.finrank L Q.asIdeal.ResidueField ≤ Module.finrank L V := by
  have : IsArtinianRing V := IsArtinianRing.of_finite L V
  have : Q.asIdeal.IsMaximal := inferInstance
  let f := IsScalarTower.toAlgHom L V Q.asIdeal.ResidueField
  have surj : Function.Surjective f := Q.asIdeal.algebraMap_residueField_surjective
  exact ⟨Module.Finite.of_surjective f.toLinearMap surj,LinearMap.finrank_le_finrank_of_surjective (f := f.toLinearMap) surj⟩

/-- A simple pole of the marked coordinate survives on every line branch of
degree prime to the characteristic. Constants and base fields can be extended. -/
theorem markedLine_coverDomain {k K E A : Type} [Field k] [Fintype k] [Field K] [Algebra k K]
    [Field E] [Algebra (RatFunc K) E] [CommRing A] [IsDomain A]
    (i : A →+* E) (inj : Function.Injective i) (r : A)
    (coordinate : i r = algebraMap (RatFunc K) E RatFunc.X)
    (degree : ¬ ringChar k ∣ Module.finrank (RatFunc K) E) :
    IsDomain (Cover k r) := by
  classical
  let p := ringChar k
  have : Fact p.Prime := ⟨CharP.char_is_prime k p⟩
  have : CharP k p := ringChar.charP k
  have : CharP K p := (Algebra.charP_iff k K p).mp inferInstance
  have : CharP (RatFunc K) p := (Algebra.charP_iff K (RatFunc K) p).mp inferInstance
  let : Algebra (ZMod p) k := (ZMod.castHom dvd_rfl k).toAlgebra
  let : Algebra k E := ((algebraMap (RatFunc K) E).comp ((algebraMap K (RatFunc K)).comp (algebraMap k K))).toAlgebra
  apply topTwist_chartCover_isDomain (p := p) i inj r
  intro h nh
  let v := RatFunc.inftyValuation K
  have pole : v.ord (RatFunc.X : RatFunc K) = -(1 : ℤ) := by simp [v,Valuation.ord_def]
  have irr := fourierPhase_smallPole_irreducible (p := p) v pole (by decide)
    (Fact.out : p.Prime).one_lt ((map_ne_zero (algebraMap k K)).mpr nh) (0 : K)
  have up := fourierPhase_primeToDegree (E := E) irr degree
  have scalar : algebraMap k E h = algebraMap (RatFunc K) E (algebraMap K (RatFunc K) (algebraMap k K h)) := rfl
  simpa only [scalar,map_zero,add_zero,map_mul,coordinate] using up

/-- Specializing a finite chart at the generic point of a phase line and
passing to *any* of its primes preserves the integral additive cover. The
coefficient field of the line is arbitrary over the original finite field. -/
theorem markedLine_fibrePrime_cover {k K R B : Type} [Field k] [Fintype k] [Field K] [Algebra k K]
    [CommRing R] [CommRing B] [Algebra R (RatFunc K)] (f : R →+* B) (fin : f.Finite)
    {d : ℕ} (rank : fieldFibreDegree f d) (small : d < ringChar k) :
    letI := f.toAlgebra
    ∀ Q : PrimeSpectrum (RatFunc K ⊗[R] B), IsDomain (Cover k (algebraMap (RatFunc K) Q.asIdeal.ResidueField RatFunc.X)) := by
  let := f.toAlgebra
  have : Module.Finite R B := fin
  intro Q
  have sz := rank (RatFunc K)
  obtain ⟨fin,le⟩ := finiteFibre_residueDegree (L := RatFunc K) Q
  apply markedLine_coverDomain (k := k) (K := K) (RingHom.id Q.asIdeal.ResidueField) Function.injective_id _ rfl
  exact Nat.not_dvd_of_pos_of_lt Module.finrank_pos ((le.trans_eq sz).trans_lt small)

end DimensionGrowth
