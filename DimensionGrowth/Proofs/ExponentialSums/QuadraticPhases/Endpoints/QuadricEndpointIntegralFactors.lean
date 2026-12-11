/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.Endpoints.QuadricEndpointOrbitEquation
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Hyperplanes.OriginalHyperplaneReduction
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-! A single pivot coefficient clears every normalized factor of the
high-rank quadric-span endpoint divisor. It is a coefficient of the balanced
ground equation, so its ideal norm obeys the same width bound. -/

public noncomputable section
open Module Matrix MvPolynomial NumberField
open scoped Classical Polynomial
namespace DimensionGrowth

private theorem pivotLine_integral {K : Type} [Field K] [NumberField K] {n d : ℕ}
    (Q : Poly (𝓞 K) n) (b : 𝓞 K) (w : Fin d → Vec (Alg K) n) (i : Fin n)
    (pivot : ∀ a, w a i = 1)
    (product : map (algebraMap (𝓞 K) (Alg K)) Q =
      C (algebraMap (𝓞 K) (Alg K) b) * ∏ a, linForm (w a)) (a : Fin d) (j : Fin n) :
    IsIntegral ℤ (algebraMap (𝓞 K) (Alg K) b * w a j) := by
  let φ := algebraMap (𝓞 K) (Alg K)
  let z (R : Type) [CommRing R] (t : Fin n) : R[X] :=
    (if t = i then Polynomial.X else 0) + (if t = j then 1 else 0)
  let P := eval₂Hom Polynomial.C (z (𝓞 K)) Q
  have inj : Function.Injective φ := by
    dsimp [φ]; rw [IsScalarTower.algebraMap_eq (𝓞 K) K (Alg K)]
    exact (algebraMap K (Alg K)).injective.comp RingOfIntegers.coe_injective
  have slice : P.map φ = Polynomial.C (φ b) * ∏ a, (Polynomial.X + Polynomial.C (w a j)) := by
    have compare : P.map φ = eval₂Hom Polynomial.C (z (Alg K)) (map φ Q) := by
      change Polynomial.mapRingHom φ (eval₂Hom Polynomial.C (z (𝓞 K)) Q) = _
      rw [map_eval₂Hom,eval₂Hom_map_hom]
      have coeff : (Polynomial.mapRingHom φ).comp Polynomial.C = Polynomial.C.comp φ := by ext; simp
      have coord : (fun t ↦ Polynomial.mapRingHom φ (z (𝓞 K) t)) = z (Alg K) := by
        funext t
        dsimp only [z]
        split_ifs <;> simp
      rw [coeff,coord]
    rw [compare,product,map_mul,eval₂Hom_C,map_prod]
    congr 1
    apply Finset.prod_congr rfl
    intro u _
    simp [linForm,z,mul_add,mul_ite,Finset.sum_add_distrib,pivot]
  have lead : P.leadingCoeff = b := by
    apply inj
    rw [←Polynomial.leadingCoeff_map_of_injective inj,slice,Polynomial.leadingCoeff_mul,
      Polynomial.leadingCoeff_C,Polynomial.leadingCoeff_prod]
    simp [(Polynomial.monic_X_add_C _).leadingCoeff]
  have root : P.eval₂ φ (-w a j) = 0 := by
    rw [Polynomial.eval₂_eq_eval_map,slice,Polynomial.eval_mul,Polynomial.eval_prod]
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ a) ?_)
    simp
  let _ : IsScalarTower ℤ (𝓞 K) (Alg K) := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim ..)
  have h : IsIntegral (𝓞 K) (φ P.leadingCoeff * (-w a j)) := φ.isIntegralElem_leadingCoeff_mul P _ root
  rw [lead,mul_neg] at h
  have int : IsIntegral ℤ (-(φ b * w a j)) := isIntegral_trans _ h
  simpa using int.neg

/-- For the normalized orbit product of degree one or two, construct
integral equations for every marked factor. After excluding the pivot,
the reduced ground equation cuts out precisely their union for every
compatible residue-field map, with both split and nonsplit orbits. -/
private theorem integralOrbitFactors {K : Type} [Field K] [NumberField K] {n d : ℕ}
    (Q : Poly (𝓞 K) n) (hom : Q.IsHomogeneous d) (pos : 1 ≤ d)
    (w : Fin d → Vec (Alg K) n) (i : Fin n) (pivot : ∀ a, w a i = 1)
    (v : Kˣ) (B : ℝ) (nonneg : 0 ≤ B)
    (width : largeCoefficients (map (algebraMap (𝓞 K) K) Q) B)
    (product : map (algebraMap (𝓞 K) (Alg K)) Q =
      C (algebraMap K (Alg K) v.val) * ∏ a, linForm (w a)) :
    ∃ (b : 𝓞 K) (h : Fin d → Vec (𝓞 (Alg K)) n),
      (b : K) = v.val ∧ b ≠ 0 ∧ ((Ideal.span {b}).absNorm : ℝ) ≤ B ∧
      (∀ a j, (h a j : Alg K) = algebraMap (𝓞 K) (Alg K) b * w a j) ∧
      ∀ (k : Type) [Field k] (φ : 𝓞 K →+* k) (ρ : 𝓞 (Alg K) →+* Alg k),
        ρ.comp (algebraMap (𝓞 K) (𝓞 (Alg K))) = (algebraMap k (Alg k)).comp φ →
        φ b ≠ 0 → ∀ x : Vec (Alg k) n,
          eval x (geometric (map φ Q)) ≠ 0 ↔ ∀ a, (fun t ↦ ρ (h a t)) ⬝ᵥ x ≠ 0 := by
  let j := algebraMap (𝓞 K) (Alg K)
  let b := Q.coeff (Finsupp.single i d)
  have atPivot : eval (Pi.single i 1) Q = b := by
    rw [eval_eq',Finset.sum_eq_single (Finsupp.single i d)]
    · have allOne (t : Fin n) : ((Pi.single i 1 : Vec (𝓞 K) n) t) ^ (Finsupp.single i d t) = 1 := by
        by_cases ht : i=t <;> simp [ht]
      simp [allOne,b]
    · intro m hm diff
      have off : ¬ m.support ⊆ {i} := by
        intro yes
        have single := Finsupp.support_subset_singleton.mp yes
        have deg := hom (mem_support_iff.mp hm)
        rw [single] at deg
        have mi : m i = d := by simpa [Finsupp.weight_apply] using deg
        exact diff (single.trans (congrArg (Finsupp.single i) mi))
      obtain ⟨t,ht,ot⟩ := Finset.not_subset.mp off
      have ti : t ≠ i := by simpa using ot
      rw [Finset.prod_eq_zero (Finset.mem_univ t)
        (show ((Pi.single i 1 : Vec (𝓞 K) n) t) ^ m t = 0 by rw [Pi.single_eq_of_ne ti,zero_pow (Finsupp.mem_support_iff.mp ht)]),mul_zero]
    · intro away; simp [notMem_support_iff.mp away]
  have scale : (b : K) = v.val := by
    apply (algebraMap K (Alg K)).injective
    have test := congrArg (eval (Pi.single i (1 : Alg K))) product
    have l : j b = eval (Pi.single i 1) (map j Q) := by
      rw [←atPivot,MvPolynomial.map_eval]
      have coordinates : j ∘ (Pi.single i 1 : Vec (𝓞 K) n) = Pi.single i 1 := by
        funext t
        by_cases ht : t=i <;> simp [ht]
      rw [coordinates]
    change j b = _
    rw [l]
    simpa [linForm,Pi.single_apply,mul_ite,pivot] using test
  have nz : b ≠ 0 := fun z ↦ v.ne_zero (scale.symm.trans (by simp [z]))
  have m : (map (algebraMap (𝓞 K) K) Q).coeff (Finsupp.single i d) = (b : K) := coeff_map ..
  have bound := width (Finsupp.single i d) (mem_support_iff.mpr (m.trans scale ▸ v.ne_zero))
  rw [m] at bound
  have base : j b = algebraMap K (Alg K) v.val := congrArg (algebraMap K (Alg K)) scale
  have eq : map j Q = C (j b) * ∏ a, linForm (w a) := base ▸ product
  let h (a : Fin d) (t : Fin n) : 𝓞 (Alg K) :=
    ⟨_,pivotLine_integral Q b w i pivot eq a t⟩
  let row (a : Fin d) : Poly (𝓞 (Alg K)) n := ∑ t, C (h a t) * X t
  let inc := algebraMap (𝓞 K) (𝓞 (Alg K))
  let ι := algebraMap (𝓞 (Alg K)) (Alg K)
  have model : C ((inc b)^(d-1)) * map inc Q = ∏ a, row a := by
    apply MvPolynomial.map_injective ι RingOfIntegers.coe_injective
    have oneRow (a : Fin d) : map ι (row a) = C (j b) * linForm (w a) := by
      simp only [row,map_sum,map_mul,map_C,map_X,linForm,Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ ↦ by change C (j b * w a t) * _ = _; rw [map_mul,mul_assoc]
    have tower : ι.comp inc = j := rfl
    rw [map_mul,map_C,map_pow,MvPolynomial.map_map,tower,eq,map_prod]
    simp only [oneRow,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    change C ((j b)^(d-1)) * (C (j b) * _) = _
    rw [map_pow,←mul_assoc,←pow_succ,Nat.sub_add_cancel pos]
  refine ⟨b,h,scale,nz,norm_le_relativeWidth nonneg b bound,fun _ _ ↦ rfl,?_⟩
  intro k _ φ ρ over good x
  have nb : ρ (inc b) ≠ 0 := by
    change (ρ.comp inc) b ≠ 0
    rw [over,RingHom.comp_apply]; exact (map_ne_zero _).mpr good
  rw [quadricEndpointProduct_reduction inc φ ρ over Q row ((inc b)^(d-1)) model
    (by rw [map_pow]; exact pow_ne_zero _ nb) x]
  simp [row,dotProduct]

private theorem endpointResidueLift {K k : Type} [Field K] [NumberField K] [Field k] [Finite k]
    (φ : 𝓞 K →+* k) : ∃ ρ : 𝓞 (Alg K) →+* Alg k,
      ρ.comp (algebraMap (𝓞 K) (𝓞 (Alg K))) = (algebraMap k (Alg k)).comp φ := by
  let p := RingHom.ker φ
  let _ : p.IsPrime := RingHom.ker_isPrime φ
  let _ : Finite (𝓞 K ⧸ p) := Finite.of_injective φ.kerLift φ.kerLift_injective
  let _ : p.IsMaximal := Ideal.Quotient.maximal_of_isField p (Finite.isField_of_domain _)
  obtain ⟨P,maximal,lies⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral
    (S := 𝓞 (Alg K)) p
  let _ := maximal
  let _ := lies
  let _ := Ideal.Quotient.field p
  let _ := Ideal.Quotient.field P
  let emb := (algebraMap k (Alg k)).comp φ.kerLift
  let _ := emb.toAlgebra
  have : Algebra.IsIntegral (𝓞 K ⧸ p) (𝓞 (Alg K) ⧸ P) := .tower_top (𝓞 K)
  let f : (𝓞 (Alg K) ⧸ P) →ₐ[𝓞 K ⧸ p] Alg k := IsAlgClosed.lift
  refine ⟨f.toRingHom.comp (Ideal.Quotient.mk P),RingHom.ext fun x ↦ ?_⟩
  exact f.commutes (Ideal.Quotient.mk p x)

/-- Clear the normalized geometric factors of this specific balanced orbit
equation. The pivot norm and the reduction identity use the same integral
polynomial and the same clearing coefficient. -/
theorem quadricEndpoint_clearOrbitEquation {K : Type} [Field K] [NumberField K] {n d : ℕ}
    (Q : Poly (𝓞 K) n) (hq : Q.IsHomogeneous d) (pos : 1 ≤ d)
    (D : Poly K n) (w : Fin d → Vec (Alg K) n) (i : Fin n) (pivot : ∀ a, w a i = 1)
    (u : Kˣ) (model : map (algebraMap (𝓞 K) K) Q = (u : K) • D)
    (eq : geometric D = ∏ a, linForm (w a)) (W : ℝ) (nonneg : 0 ≤ W)
    (size : largeCoefficients ((u : K) • D) W) :
    ∃ (b : 𝓞 K) (h : Fin d → Vec (𝓞 (Alg K)) n), b ≠ 0 ∧
      ((Ideal.span {b}).absNorm : ℝ) ≤ W ∧
      (∀ a, h a i = algebraMap (𝓞 K) (𝓞 (Alg K)) b) ∧
      (∀ a (x : Vec (Alg K) n), w a ⬝ᵥ x = 0 ↔ (fun t ↦ (h a t : Alg K)) ⬝ᵥ x = 0) ∧
      ∀ (k : Type) [Field k] [Fintype k] (φ : 𝓞 K →+* k), ∃ ρ : 𝓞 (Alg K) →+* Alg k,
        ρ.comp (algebraMap (𝓞 K) (𝓞 (Alg K))) = (algebraMap k (Alg k)).comp φ ∧
        (φ b ≠ 0 → ∀ x : Vec (Alg k) n,
          eval x (geometric (map φ Q)) ≠ 0 ↔ ∀ a, (fun t ↦ ρ (h a t)) ⬝ᵥ x ≠ 0) := by
  have over : map (algebraMap (𝓞 K) (Alg K)) Q =
      C (algebraMap K (Alg K) u.val) * ∏ a, linForm (w a) := by
    rw [IsScalarTower.algebraMap_eq (𝓞 K) K (Alg K),← MvPolynomial.map_map,model,smul_eq_C_mul,
      map_mul,map_C,←eq,geometric]
  obtain ⟨b,h,scale,nz,bound,entries,good⟩ :=
    integralOrbitFactors Q hq pos w i pivot u W nonneg (model.symm ▸ size) over
  have nb : algebraMap (𝓞 K) (Alg K) b ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply (𝓞 K) K (Alg K)]
    apply (map_ne_zero _).mpr
    change (b : K) ≠ 0
    rw [scale]; exact u.ne_zero
  refine ⟨b,h,nz,bound,?_,?_,?_⟩
  · intro a
    apply RingOfIntegers.ext
    rw [entries,pivot,mul_one]
    rfl
  · intro a x
    have eqh : (fun t ↦ (h a t : Alg K)) = algebraMap (𝓞 K) (Alg K) b • w a := funext (entries a)
    rw [eqh,smul_dotProduct,smul_eq_mul,mul_eq_zero]
    simp [nb]
  · intro k _ _ φ
    obtain ⟨ρ,over⟩ := endpointResidueLift φ
    exact ⟨ρ,over,good k φ ρ over⟩

/-- Specialize all factors of the original marked flag after excluding a
single nonzero coefficient. The norm bound uses only the coefficient height
of the descended orbit equation and a constant for the fixed number field. -/
theorem quadricEndpoint_markedFactorReduction (K : Type) [Field K] [NumberField K] :
    ∃ c ≥ (1 : ℝ), ∀ {n : ℕ} {F : Poly K n}, F.IsHomogeneous 3 → effective F = n →
    ∀ {A S : Submodule (Alg K) (Vec (Alg K) n)} {H : Submodule K (Vec K n)},
      normalFlag (geometric F) A S (baseSpace H) 4 → finrank (Alg K) S + 3 = n →
      finrank (Alg K) A = 3 → ∀ J : Submodule (Alg K) (Vec (Alg K) n),
      finrank (Alg K) J + 1 = n → J ≠ baseSpace H →
      (∀ a ∈ A, ∀ x ∈ J, eval x (polar (geometric F) a) = 0) →
      let T := Set.range (fun σ : Alg K ≃ₐ[K] Alg K ↦ geometricPlaneAction n σ J)
      ∃ (Q : Poly (𝓞 K) n) (b : 𝓞 K) (h : Fin T.ncard → Vec (𝓞 (Alg K)) n)
        (e : Fin T.ncard ≃ T) (i : Fin n),
        Q.totalDegree = T.ncard ∧ T.ncard ≤ 2 ∧ b ≠ 0 ∧
        ((Ideal.span {b}).absNorm : ℝ) ≤ c * coeffHeight (map (algebraMap (𝓞 K) K) Q) ∧
        (∀ a, h a i = algebraMap (𝓞 K) (𝓞 (Alg K)) b) ∧
        (∀ a x, x ∈ (e a).val ↔ (fun t ↦ (h a t : Alg K)) ⬝ᵥ x = 0) ∧
        quadricEndpointOpen (geometric F) A (baseSpace H) 4 =
          {x | x ∉ baseSpace H ∧ eval x (geometric (map (algebraMap (𝓞 K) K) Q)) ≠ 0} ∧
        ∀ (k : Type) [Field k] [Fintype k] (φ : 𝓞 K →+* k), ∃ ρ : 𝓞 (Alg K) →+* Alg k,
          ρ.comp (algebraMap (𝓞 K) (𝓞 (Alg K))) = (algebraMap k (Alg k)).comp φ ∧
          (φ b ≠ 0 → ∀ x : Vec (Alg k) n,
            eval x (geometric (map φ Q)) ≠ 0 ↔ ∀ a, (fun t ↦ ρ (h a t)) ⬝ᵥ x ≠ 0) := by
  obtain ⟨c,one,orbit⟩ := quadricEndpoint_integralOrbitEquation K
  refine ⟨c,one,?_⟩
  intro n F hom full A S H flag width rad J jdim off factor T
  obtain ⟨pos,two,D,Q,u,w,e,i,pivot,kernel,eq,hq,deg,model,size,mask⟩ :=
    orbit hom full flag width rad J jdim off factor
  have hc : 0 ≤ c * coeffHeight D :=
    mul_nonneg (zero_le_one.trans one) (Height.mulHeight_pos _).le
  obtain ⟨b,h,nb,bound,entries,zeros,residue⟩ :=
    quadricEndpoint_clearOrbitEquation Q hq pos D w i pivot u model eq _ hc size
  refine ⟨Q,b,h,e,i,deg,two,nb,?_,entries,fun a x ↦ (kernel a x).trans (zeros a x),mask,residue⟩
  rw [model,show coeffHeight ((u : K) • D) = coeffHeight D from Finsupp.mulHeight_smul D.coeff u.ne_zero]
  exact bound

end DimensionGrowth
