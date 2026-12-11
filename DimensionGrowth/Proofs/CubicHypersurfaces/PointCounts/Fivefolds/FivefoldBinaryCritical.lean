/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Fivefolds.FivefoldBinaryBlock
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.CoordinateDimension
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularCodimension
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.SectionSingularLocus
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Projection

/-! At generic binary rank two, a vanishing critical value would give a
seven-dimensional locus of singular points on the original nine-variable
cone. The parameter field need not be algebraically closed. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

/-- Polynomial parameters taking all values of a principal open subset
over k give the same lower dimension bound after extension to its algebraic
closure. The parameters need only be evaluated at k-rational points. -/
theorem geometricDimension_of_openParameters {k : Type} [Field k] [Infinite k] {n m : ℕ}
    (S : Set (Vec (Alg k) n)) (f : Fin m → Poly k n) (E : Poly k m) (ne : E ≠ 0)
    (hit : ∀ y : Vec k m, eval y E ≠ 0 → ∃ x : Vec k n, (algebraMap k (Alg k)) ∘ x ∈ S ∧
      ∀ i, eval x (f i) = y i) : (m : WithBot ℕ∞) ≤ affineDim S := by
  classical
  let ι := algebraMap k (Alg k)
  let I := vanishingIdeal (Alg k) S
  let π := Ideal.Quotient.mkₐ (Alg k) I
  let φ := aeval (R := Alg k) (fun i ↦ geometric (f i))
  let v (i) := π (geometric (f i))
  apply independent_coordinates_le_dimension (k := Alg k) (x := v)
  apply algebraicIndependent_iff.mpr
  intro P zero
  have comp : π.comp φ = aeval v := by ext; simp [φ,v]
  have mem : φ P ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp ((DFunLike.congr_fun comp P).trans zero)
  have val (x : Vec k n) (F : Poly k n) : eval (ι ∘ x) (geometric F) = ι (eval x F) :=
    (MvPolynomial.map_eval ..).symm
  have van (y : Vec k m) (good : eval y E ≠ 0) : eval (ι ∘ y) P = 0 := by
    obtain ⟨x,hx,values⟩ := hit y good
    have hz := mem_vanishingIdeal_iff.mp mem (ι ∘ x) hx
    change aeval (R := Alg k) (ι ∘ x) (aeval (fun i ↦ geometric (f i)) P) = 0 at hz
    rw [comp_aeval_apply] at hz
    have recover : (fun i ↦ aeval (R := Alg k) (ι ∘ x) (geometric (f i))) = ι ∘ y := by
      funext i
      exact (val x (f i)).trans (congrArg ι (values i))
    rwa [recover] at hz
  have prod : geometric E * P = 0 := by
    apply MvPolynomial.funext_set (fun _ ↦ Set.range ι) (fun _ ↦ Set.infinite_range_of_injective ι.injective)
    intro z hz
    choose y hy using fun i ↦ hz i (Set.mem_univ _)
    have eq : ι ∘ y = z := funext hy
    rw [← eq,map_mul,map_zero]
    by_cases good : eval y E = 0
    · have zeroE : eval (ι ∘ y) (geometric E) = 0 := (MvPolynomial.map_eval ..).symm.trans ((congrArg ι good).trans ι.map_zero)
      rw [zeroE,zero_mul]
    · rw [van y good,mul_zero]
  exact (mul_eq_zero.mp prod).resolve_left (fun h ↦ ne (MvPolynomial.map_injective ι ι.injective (h.trans (map_zero _).symm)))

variable {m : ℕ}

/-- If the critical numerator is zero as a polynomial, the open critical
graph consists of singular points of the quotient cubic. The norm identity
and its first derivatives suffice, with all denominators checked at the given parameter. -/
private theorem binaryCritical_singularGraph {k : Type} [Field k] [CharZero k] (G : Poly k (m+2))
    (σ : Equiv.Perm (Fin (m+2))) (q : Fin 6 → Poly k m)
    (values : ∀ x, eval x G = affineBinaryValue (fun i ↦ eval (binaryBlockBase σ x) (q i)) (x (σ (binaryFirstIndex m))) (x (σ (binarySecondIndex m))))
    (van : affineBinaryCritical q = 0) (z : Vec k m) (ha : eval z (q 0) ≠ 0)
    (hd : eval z (affineBinaryDiscriminant q) ≠ 0) :
    ∃ y ∈ singularCone G, binaryBlockBase σ y = z := by
  let rows (i : Fin m) := σ (i.castAdd 2)
  let Q (i : Fin 6) := rename rows (q i)
  let Δ := affineBinaryDiscriminant Q
  let H := 2*Q 0*Q 4-Q 1*Q 3
  let U := Δ*X (σ (binarySecondIndex m))-H
  let V := 2*Q 0*X (σ (binaryFirstIndex m))+Q 1*X (σ (binarySecondIndex m))+Q 3
  let P := 4*Q 0*Δ
  have zero : affineBinaryCritical Q = 0 := by
    simpa only [Q,affineBinaryCritical,affineBinaryDiscriminant,map_add,map_sub,map_pow,map_mul,
      map_ofNat,map_zero] using congrArg (rename (R := k) rows) van
  have form : G = affineBinaryValue Q (X (σ (binaryFirstIndex m))) (X (σ (binarySecondIndex m))) := binaryBlock_polynomial values
  have identity : P*G = Δ*V^2-U^2 := by
    have h := affineBinary_normIdentity Q (X (σ (binaryFirstIndex m))) (X (σ (binarySecondIndex m)))
    rw [zero,← form] at h
    linear_combination h
  let X₂ := eval z (2*q 0*q 4-q 1*q 3)/eval z (affineBinaryDiscriminant q)
  let X₁ := -(eval z (q 1)*X₂+eval z (q 3))/(2*eval z (q 0))
  let t : Vec k 2 := ![X₁,X₂]
  let y : Vec k (m+2) := (Fin.append z t) ∘ σ.symm
  have base : binaryBlockBase σ y = z := by ext i; simp [binaryBlockBase,y]
  have coords (i : Fin 2) : y (σ (Fin.natAdd m i)) = t i := by simp [y]
  have one : y (σ (binaryFirstIndex m)) = X₁ := coords 0
  have two : y (σ (binarySecondIndex m)) = X₂ := coords 1
  have atQ (i) : eval y (Q i) = eval z (q i) := by
    change eval y (rename rows (q i)) = _
    rw [eval_rename]; exact congrArg (fun w ↦ eval w (q i)) base
  have atD : eval y Δ = eval z (affineBinaryDiscriminant q) := by
    simp [Δ,affineBinaryDiscriminant,atQ]
  have atH : eval y H = eval z (2*q 0*q 4-q 1*q 3) := by simp [H,atQ]
  have pu : eval y U = 0 := by simp only [U,map_sub,map_mul,atD,atH,eval_X,two,X₂]; field_simp; ring
  have pv : eval y V = 0 := by simp only [V,map_add,map_mul,map_ofNat,atQ,eval_X,one,two,X₁]; field_simp; ring
  have pp : eval y P ≠ 0 := by simp [P,atQ,atD,ha,hd]
  have gy : eval y G = 0 := by
    have eq := congrArg (eval y) identity
    simpa [pu,pv,pp] using eq
  refine ⟨y,⟨gy,fun i ↦ ?_⟩,base⟩
  have eq := congrArg (fun B ↦ eval y (pderiv i B)) identity
  simp [Derivation.leibniz,gy,pu,pv,sq] at eq
  exact eq.resolve_left pp

/-- Normality in codimension one forces a generically nonzero critical
numerator whenever the binary block has generic rank two. -/
theorem binaryBlockCritical_ne_zero {K : Type} [Field K] [NumberField K] {F : Poly K ((m+2)+2)}
    (geo : geoForm 3 F) (normal : ¬singularCodim F 1) (G : Poly K (m+2)) (L : Vec K ((m+2)+2) →ₗ[K] Vec K (m+2))
    (sur : Function.Surjective L) (factor : ∀ x, eval x F = eval (L x) G) (σ : Equiv.Perm (Fin (m+2)))
    (q : Fin 6 → Poly K m)
    (values : ∀ x, eval x G = affineBinaryValue (fun i ↦ eval (binaryBlockBase σ x) (q i)) (x (σ (binaryFirstIndex m))) (x (σ (binarySecondIndex m))))
    (ha : q 0 ≠ 0) (hd : affineBinaryDiscriminant q ≠ 0) : affineBinaryCritical q ≠ 0 := by
  intro zero
  let V := LinearMap.ker L
  have dim := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_fin_fun,finrank_fin_fun] at dim
  have kerRank : finrank K V = 2 := by dsimp [V]; omega
  let e := (finBasisOfFinrankEq K V kerRank).equivFun
  obtain ⟨W,compl⟩ := V.exists_isCompl
  let J := e.toLinearMap.comp (V.projectionOnto W compl)
  have ret (v : V) : J (v : Vec K ((m+2)+2)) = e v := by simp [J]
  let P (i : Fin (m+2)) : Poly K ((m+2)+2) := Fin.append
    (fun j : Fin m ↦ linearPullback L (X (σ (j.castAdd 2)))) (fun j : Fin 2 ↦ linearPullback J (X j)) i
  let E := rename (Fin.castAdd 2 : Fin m → Fin (m+2)) (q 0*affineBinaryDiscriminant q)
  have ne : E ≠ 0 := (rename_eq_zero_iff_of_injective _ (Fin.castAdd_injective m 2)).not.mpr (mul_ne_zero ha hd)
  have form : F = linearPullback L G := MvPolynomial.funext fun x ↦ (factor x).trans (eval_linearPullback L x G).symm
  have lower := geometricDimension_of_openParameters (singularCone (geometric F)) P E ne (by
    intro t openSet
    let z (j : Fin m) := t (j.castAdd 2)
    let v (j : Fin 2) := t (Fin.natAdd m j)
    have good : eval z (q 0)*eval z (affineBinaryDiscriminant q) ≠ 0 := by simpa [E,z,eval_rename,Function.comp_def] using openSet
    obtain ⟨y,node,base⟩ := binaryCritical_singularGraph G σ q values zero z (left_ne_zero_of_mul good) (right_ne_zero_of_mul good)
    obtain ⟨x₀,hx₀⟩ := sur y
    let h : V := e.symm (v-J x₀)
    let x := x₀+(h : Vec K ((m+2)+2))
    have lx : L x = y := by rw [show L x = L x₀+L h from map_add ..,hx₀,show L h = 0 from h.property,add_zero]
    have jx : J x = v := by rw [show J x = J x₀+J h from map_add ..,ret,show e h = v-J x₀ from e.apply_symm_apply _,add_sub_cancel]
    let ι := algebraMap K (Alg K)
    have gy : eval x F = 0 := (factor x).trans (lx ▸ node.1)
    have grad (i) : eval x (pderiv i F) = 0 := by
      change gradientAt F x i = 0
      rw [form,gradientAt_linearPullback,lx]
      exact Finset.sum_eq_zero fun j _ ↦ mul_eq_zero_of_left (node.2 j) _
    refine ⟨x,⟨?_,?_⟩,?_⟩
    · exact (MvPolynomial.map_eval ι x F).symm.trans ((congrArg ι gy).trans ι.map_zero)
    · intro i
      change eval (ι ∘ x) (pderiv i (map ι F)) = 0
      rw [pderiv_map,← MvPolynomial.map_eval,grad,map_zero]
    · intro i
      cases i using Fin.addCases (m := m) (n := 2) with
      | left i => simpa [P,eval_linearPullback,lx,binaryBlockBase,z] using congrFun base i
      | right i => simp [P,eval_linearPullback,jx,v])
  obtain ⟨c,positive,k,dimS,eq⟩ := cubic_singularCodim_exists geo
  rw [dimS] at lower
  have lowerRank : m+2 ≤ k := by exact_mod_cast lower
  exact normal ⟨k,dimS,by omega⟩

alias fivefoldBinaryCritical_ne_zero := binaryBlockCritical_ne_zero

end DimensionGrowth
