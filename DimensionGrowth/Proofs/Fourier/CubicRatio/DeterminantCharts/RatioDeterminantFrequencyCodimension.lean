/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.Descent.RatioScalarPublicGraph
public import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierSignedChartCodimension
import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.HyperplaneSections.BettiSectionChartDimension

/-! Fourier support in the two linear frequencies of the unit scalar
fibre in the six-variable regular-pencil count, retaining the original quadratic determinant sign. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial
namespace DimensionGrowth.RatioLeray
open EndpointOrthogonality BettiPhaseGraph KummerSign EllipticArtinSchreier DimensionGrowth.Fourier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 140000
variable {k : Type} [Field k] [Fintype k]
local notation "K" => Alg k
section Localization
variable (D : Poly (Alg k) 2)
local notation "S" => Localization.Away D
local notation "j" => algebraMap (Poly (K) 2) (S)
local notation "t" => fun i : Fin 2 ↦ (j) (X i)

private def localizedFrequencyGraph (r : S) : Twists k 0 (2+1) 2 where
  domain _ := Set.range (fun a : (S) →ₐ[K] K ↦ a ∘ Fin.append (t) ![r])
  phase := X (((0 : Fin 1).natAdd 2).natAdd 0)
  outputs i := X ((i.castAdd 1).natAdd 0)

omit [Fintype k] in
private theorem localizedPoint_ext (a b : (S) →ₐ[K] K) (pair : ∀ i : Fin 2, a ((t) i) = b ((t) i)) : a=b := by
  apply IsLocalization.algHom_ext (Submonoid.powers D)
  exact MvPolynomial.algHom_ext pair

omit [Fintype k] in
private theorem localizedFrequencyGraph_finite (r : S) : (localizedFrequencyGraph D r).finiteFibres := by
  intro z w
  apply Set.Subsingleton.finite
  rintro _ ⟨⟨a,rfl⟩,ha⟩ _ ⟨⟨b,rfl⟩,hb⟩
  have output (x : Vec K (2+1)) : (localizedFrequencyGraph D r).D z x = front x := by
    funext i
    simp only [Twists.D,localizedFrequencyGraph,geometric,map_X,eval_X,Fin.append_right,front]
  have eq := (Set.mem_singleton_iff.mp ha).trans (Set.mem_singleton_iff.mp hb).symm
  rw [output,output] at eq
  have ab : a=b := localizedPoint_ext D a b (fun i ↦ by simpa [front] using congrFun eq i)
  rw [ab]

end Localization

omit [Fintype k] in
private theorem pencilNumerator_linear (P : Pencil (Alg k) 6) (ν : Vec (Alg k) 6) (w : Vec (Alg k) 2) :
    pencilNumerator P ν w = pencilNumerator P ν 0 + (C (w 0)*X 0+C (w 1)*X 1)*(pencilPolynomial P).det := by
  simp only [pencilNumerator,linForm,Fin.sum_univ_two,Pi.zero_apply,map_zero,zero_mul,add_zero]
  ring

attribute [local irreducible] pencilPolynomial pencilNumerator pencilPhase

/-- At each fixed six-dimensional geometric frequency the public rank
support in the two remaining frequencies has codimension at least q−2.
In particular the third-degree support has proper closure on every slice. -/
theorem determinantUnitScalar_frequencyCodimension (P : Pencil (Alg k) 6) (ν : Vec (Alg k) 6)
    (nz : (pencilPolynomial P).det ≠ 0) (ψ : AddChar k ℂ) (nt : ψ ≠ 1) (odd : ringChar k ≠ 2)
    (q : ℕ) (high : 2 ≤ q) :
    codimAtLeast {w : Vec (Alg k) 2 | referenceEtale.rank (dilation (determinantPencilFibre P ν w)) ψ ![1] q ≠ 0} (q-2) := by
  classical
  let D := (pencilPolynomial P).det
  let S := Localization.Away D
  let j := algebraMap (Poly (K) 2) S
  let t (i : Fin 2) := j (X i)
  let r := chartFraction D (pencilNumerator P ν 0)
  let x := Fin.append t ![r]
  let T := localizedFrequencyGraph D r
  have := Localization.Away.isDomain nz
  have un : IsUnit (j D) := IsLocalization.Away.algebraMap_isUnit D
  have two : IsUnit (2:S) := by simpa only [map_ofNat] using (Deligne.geometricTwo_neZero odd).out.isUnit.map (algebraMap (K) S)
  let et := (cover_finiteEtale (j D) un two).1
  choose L _ ranks using fun w : Vec K 2 ↦ determinantDilation_scalarRanks P ν w nz (1:(K)ˣ) odd ψ
  have inj : Function.Injective (fun a : S →ₐ[K] K ↦ a ∘ x) := by
    intro a b h
    exact localizedPoint_ext D a b (fun i ↦ by simpa [x] using congrFun h (i.castAdd 1))
  have inside (a : S →ₐ[K] K) : a ∘ x ∈ T.domain 0 := ⟨a,rfl⟩
  have dim : topologicalKrullDim (Spec (.of S)) ≤ (2:ℕ) :=
    (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim S).le.trans (multiplierChart_ringDimension D)
  have phase (w : Vec K 2) :
      aeval x (T.phasePolynomial 0 w) = chartFraction D (C ((1 : (K)ˣ):K) * pencilNumerator P ν w) := by
    simp only [Twists.phasePolynomial,T,localizedFrequencyGraph,geometric,map_X,aeval_X,x,
      Fin.append_right,Fin.append_left,map_add,map_mul,aeval_C,Matrix.cons_val_zero,Fin.sum_univ_two,
      Units.val_one,map_one,one_mul]
    rw [pencilNumerator_linear,chartFraction, map_add, map_mul, add_mul]
    have dj : algebraMap (Poly (K) 2) (Localization.Away D) (pencilPolynomial P).det *
        IsLocalization.Away.invSelf (S:=Localization.Away D) D = 1 := IsLocalization.Away.mul_invSelf D
    simp only [map_add,map_mul,t,r,chartFraction, mul_assoc,j]
    rw [dj,mul_one]
    rfl
  have compare (w : Vec K 2) : referenceEtale.rank (dilation (determinantPencilFibre P ν w)) ψ ![1] q =
      compactTowerRank (L w).j (signedTower (k:=k) (chartFraction D (C ((1:(K)ˣ):K) * pencilNumerator P ν w)) (j D) et)
        geometricCoefficientEmbedding ψ q := ranks w q
  simpa only [compare,phase] using T.chartOutput_signedRankCodimension geometricCoefficientEmbedding ψ 0 x (j D) et un
    odd nt (localizedFrequencyGraph_finite D r) inj inside L 2 q dim high

end DimensionGrowth.RatioLeray
