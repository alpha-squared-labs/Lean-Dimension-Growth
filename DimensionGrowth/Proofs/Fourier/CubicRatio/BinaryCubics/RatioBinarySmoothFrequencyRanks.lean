/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.BinaryCubics.RatioBinarySmoothTorusRows
public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioLisseFibreRankTransport
public import DimensionGrowth.Proofs.Fourier.CubicRatio.BinaryCubics.RatioBinaryFrequencyCodimension

/-! The public ranks of a smooth binary cubic are constant along the full
frequency plane. The affine Fourier support estimate then gives their
vanishing above the middle degree. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial Stacks.EtaleCohomology
namespace DimensionGrowth.RatioLeray
open CubicRatio EndpointOrthogonality BettiPhaseGraph KummerSign DimensionGrowth.Fourier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
local notation "sp" h:arg => Spec.map (CommRingCat.ofHom h)
variable {k : Type} [Field k] [Fintype k]
local notation "K" => Alg k
local notation "A" => Poly (K) 2
local notation "T" => Poly (A) 2
variable (P : Poly (Alg k) 2) (hom : P.IsHomogeneous 3) (smooth : singularCone P ⊆ {0}) (v : (Alg k)ˣ)
  (odd : ringChar k ≠ 2) (tame : Nat.Coprime 3 (ringChar k)) (ψ : AddChar k ℂ)
local notation "F" w:arg => C (v:K) * P + (C ((w : Vec K 2) 0)*X 0 + C (w 1)*X 1 : A)
local notation "rank" w:arg q:arg => referenceEtale.rank (geometricPolynomialPhase Set.univ (F w)) ψ 0 q
local notation "f" => Spec.algebraMap (A) (T)
local notation "p" => Spec.algebraMap (K) (A)
local notation "ι" => geometricCoefficientEmbedding
local notation "a₀" => Units.map ((algebraMap (K) (A)).toMonoidHom) v
local notation "phase" => C ((a₀):A) * MvPolynomial.map (algebraMap (K) (A)) P +
  (C (X 0 : A)*X 0 + C (X 1 : A)*X 1 : T)
local instance : LocallyOfFiniteType (f) :=
  HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
local instance : LocallyOfFinitePresentation (f) := LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
local instance : LocallyOfFiniteType (p) :=
  HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)

include hom smooth odd tame in
/-- All spatial linear frequencies give the same public rank in every
degree, including at frequencies over the algebraic closure. -/
theorem binarySmooth_frequencyRanks (q : ℕ) (w z : Vec (Alg k) 2) : rank w q = rank z q := by
  let B := BigEtaleSite.containing (Spec (.of (A)))
  let hy : B.Contains (Spec (.of (A))) := BigEtaleSite.contains_containing _
  let Y := B.obj _ hy
  let J := polynomialSpaceCompactification (A) 2
  have two : IsUnit (2:T) := by
    simpa only [map_ofNat] using (Deligne.geometricTwo_neZero odd).out.isUnit.map (algebraMap (K) (T))
  let et := (cover_finiteEtale (1:T) isUnit_one two).1
  have loc := binarySmoothAffine_signedRows P hom smooth (a₀) (X 0 : A) (X 1 : A) odd tame (ι) ψ J et q
  let pt (x : Vec K 2) : GeometricPoint Y.obj := ⟨K,sp (eval x)⟩
  let gr (x : Vec K 2) := geometricSignedFibreRank (ι) 1 et (phase) B Y (f) (stacksCompactification J) ψ (pt x) q
  have compare (x : Vec K 2) : gr x = rank x q := by
    let g := MvPolynomial.map (σ:=Fin 2) (eval x)
    have sq : IsPullback (sp g) (p) (f) (sp (eval x)) := (isPullback_SpecMap_of_isPushout _ _ _ _
      (Stacks.AlgebraicGeometry.ProjBaseChange.isPushout_mvPolynomial_map (eval x) (Fin 2))).flip
    obtain ⟨L,et',rankEq⟩ := binaryPolynomial_scalarRanks (F x) odd ψ
    have fib := geometricRank_onCartesianFibre (ι) ψ (phase) 1 et B Y (f) J sq L odd q
    have hg : g (phase) = F x := by
      rw [g.map_add,g.map_mul,g.map_add,g.map_mul,g.map_mul]
      dsimp only [g]
      rw [MvPolynomial.map_C,MvPolynomial.map_C,MvPolynomial.map_C,
        MvPolynomial.map_X,MvPolynomial.map_X,MvPolynomial.map_map]
      have scal : (eval x).comp (algebraMap (K) (A)) = RingHom.id (K) := RingHom.ext (fun a ↦ eval_C a)
      rw [scal,MvPolynomial.map_id,eval_X,eval_X]
      change C (eval x (C (v:K))) * P + _ = _
      rw [eval_C]
    have base (a : k) : g (algebraMap k (T) a) = algebraMap k (A) a := by
      change g (C (C (algebraMap k (K) a))) = C (algebraMap k (K) a)
      rw [show g (C (C (algebraMap k (K) a))) = C (eval x (C (algebraMap k (K) a))) from MvPolynomial.map_C _ _,eval_C]
    let e := signedTower_baseChange (k:=k) g base _ _ _ _ hg (map_one g) et et'
    exact fib.trans ((compactTowerRank_congr L.j e (ι) ψ q).trans (rankEq q).symm)
  let : ConnectedSpace Y.obj := IrreducibleSpace.connectedSpace (PrimeSpectrum (A))
  exact (compare w).symm.trans ((signedRowLisse_fibreRanks (ι) ψ (phase) 1 et B Y (f) J q loc (pt w) (pt z)).trans (compare z))

include hom smooth odd tame in
/-- For a nonzero scalar multiple of a smooth homogeneous binary cubic
the original compact rank of every linear perturbation vanishes above two. -/
theorem binarySmooth_scalarRank_above (nt : ψ ≠ 1) (w : Vec (Alg k) 2) (q : ℕ) (high : 2 < q) : rank w q = 0 := by
  obtain ⟨z,zero⟩ := binaryPolynomial_exists_frequencyZero (C (v:K)*P) ψ nt odd q high
  exact (binarySmooth_frequencyRanks P hom smooth v odd tame ψ q w z).trans zero

end DimensionGrowth.RatioLeray
