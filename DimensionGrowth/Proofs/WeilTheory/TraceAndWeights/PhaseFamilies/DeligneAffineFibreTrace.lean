/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CoefficientSystems.DeligneFinitePhaseRealization
public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FourierKernelRanks
public import DimensionGrowth.Proofs.ExponentialSums.GaussSums.CharacterSums

/-! The geometric ranks and the extension sum on a complete affine-linear
fibre. The coefficients are recovered at the origin and the coordinate
vectors, so the phase need only be affine at this particular parameter. -/
@[expose] public noncomputable section
open scoped Classical
open MvPolynomial
namespace DimensionGrowth.Deligne
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k E : Type} [Field k] [Fintype k] [Field E] [Fintype E] [Algebra k E] [FiniteDimensional k E]
    {m n : ℕ} (A : Phase k m n)
def affineSlope (z : Vec (Alg k) m) (i : Fin n) :=
  A.value z (Pi.single i 1) - A.value z 0

def UnitAffineFibre (z : Vec (Alg k) m) : Prop :=
  A.domain z = Set.univ ∧ (∀ x, A.unit z x = 1) ∧
    ∀ x, A.value z x = dot (affineSlope A z) x + A.value z 0

theorem unitAffineFibre_rank (z : Vec (Alg k) m) (aff : UnitAffineFibre A z)
    (base : EtaleData) (ι : EllipticArtinSchreier.Coeff →+* ℂ) (odd : ringChar k ≠ 2)
    (ψ : AddChar k ℂ) (nt : ψ ≠ 1) (i : ℕ) :
    (base.withGeometricRanks ι).rank A ψ z i = if affineSlope A z = 0 ∧ i = 2*n then 1 else 0 := by
  let w := affineSlope A z
  let c := A.value z 0
  let P : Poly (Alg k) n := (∑ j, X j * C (w j)) + C c
  have fibre : A.geometricFibre z = geometricPolynomialPhase Set.univ P := by
    unfold Phase.geometricFibre geometricPolynomialPhase
    congr 1
    · exact _root_.funext fun _ ↦ aff.1
    · funext _ x
      rw [aff.2.2]
      change (∑ j, w j*x j)+c = (MvPolynomial.eval x) ((∑ j, X j*C (w j))+C c)
      rw [MvPolynomial.eval_add,MvPolynomial.eval_sum,MvPolynomial.eval_C]
      apply congrArg (· + c)
      exact Finset.sum_congr rfl fun i _ ↦ by rw [MvPolynomial.eval_mul,MvPolynomial.eval_X,MvPolynomial.eval_C,mul_comm]
    · funext _ x
      exact aff.2.1 x
  rw [geometricRanks_fibre base ι k m n A ψ z i,fibre]
  by_cases zero : w = 0
  · have eq : P = C c := by simp [P,zero]
    rw [eq,Fourier.geometricRanks_constantPhase base odd c i ι ψ]
    simp [show affineSlope A z = 0 from zero]
  · rw [Fourier.geometricRanks_vectorPhase base odd w c zero i ι ψ nt]
    simp [show affineSlope A z ≠ 0 from zero]

variable (j : E →ₐ[k] Alg k) (z : Vec E m) (ψ : AddChar k ℂ)
local notation "t" => extendVec j.toRingHom z

theorem unitAffineFibre_extensionSum (desc : A.definedOver) (aff : UnitAffineFibre A (t)) (nt : ψ ≠ 1) :
    extensionSum A j ψ z =
      if affineSlope A (t) = 0 then (Fintype.card E : ℂ)^n * extendChar ψ (geometricValue j (A.value (t) 0)) else 0 := by
  let c := geometricValue j (A.value (t) 0)
  let val (y : Vec E n) := geometricValue j (A.value (t) (extendVec j.toRingHom y))
  let w (i : Fin n) := val (Pi.single i 1)-c
  have ov (y : Vec E n) : j (val y) = A.value (t) (extendVec j.toRingHom y) :=
    (phaseFibre_values_descend j A desc z y (aff.1 ▸ Set.mem_univ _)).1
  have zero : extendVec j.toRingHom (0 : Vec E n) = 0 := funext fun _ ↦ map_zero j
  have hc : j c = A.value (t) 0 := by simpa only [val,c,zero] using ov 0
  have step (i : Fin n) : extendVec j.toRingHom (Pi.single i 1 : Vec E n) = Pi.single i 1 := by
    ext u
    by_cases h : u = i <;> simp [extendVec,h]
  have hw (i : Fin n) : j (w i) = affineSlope A (t) i := by
    simp only [w,map_sub,ov,step,hc,affineSlope]
  have eval (y : Vec E n) : val y = dot w y + c := by
    apply j.injective
    change j (val y) = j (dot w y+c)
    rw [ov,aff.2.2,map_add,hc]
    simp only [dot,map_sum,map_mul,hw,extendVec,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom]
  have slope : w = 0 ↔ affineSlope A (t) = 0 := by
    constructor
    · intro eq
      exact _root_.funext fun i ↦ (hw i).symm.trans (by simp [eq])
    · intro eq
      exact _root_.funext fun i ↦ j.injective (((hw i).trans (congrFun eq i)).trans (map_zero j).symm)
  let Ψ := extendChar (E := E) ψ
  have hΨ : Ψ ≠ 1 := by
    obtain ⟨u,hu⟩ := AddChar.ne_one_iff.mp nt
    obtain ⟨a,ha⟩ := Algebra.trace_surjective k E u
    apply AddChar.ne_one_iff.mpr
    refine ⟨a,?_⟩
    change ψ (Algebra.trace k E a) ≠ 1
    rwa [ha]
  have one : geometricValue j (1 : Alg k) = 1 := by
    have h : geometricValue j (j (1 : E)) = 1 := Function.leftInverse_invFun j.injective _
    rwa [map_one] at h
  change (∑ y : Vec E n, if extendVec j.toRingHom y ∈ A.domain (t) then
    (quadraticChar E (geometricValue j (A.unit (t) (extendVec j.toRingHom y))) : ℂ) * Ψ (val y) else 0) = _
  simp only [aff.1, Set.mem_univ,ite_true,aff.2.1,one,map_one,Int.cast_one,one_mul,eval,AddChar.map_add_eq_mul,
    ← Finset.sum_mul,sum_char_dot Ψ hΨ,slope]
  split <;> simp [c,Ψ]

end DimensionGrowth.Deligne
