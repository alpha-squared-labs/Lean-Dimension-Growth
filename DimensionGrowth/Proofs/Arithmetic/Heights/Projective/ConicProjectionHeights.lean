/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.TwistedChowRecovery
import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.PlaneCurves.ConicChowGrid
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.SectionPolarTests

/-! Bounded integral projections of a smooth conic that preserve its
coefficient height up to an arbitrary positive exponent loss. -/

public noncomputable section
open Matrix MvPolynomial
namespace DimensionGrowth

/-- A translated twisted cubic meets a given plane at at most three
distinct integer parameters, even when the affine conic is empty. -/
theorem twistedCentre_plane_exceptions {k : Type} [Field k] [CharZero k]
    (y : Vec k 4) (ny : y ≠ 0) (a : Vec k 3) (T : Finset ℤ) :
    ∃ bad : Finset ℤ, bad.card ≤ 3 ∧
      ∀ t ∈ T, t ∉ bad → dot y (conicCentre (twistedCentreTail a (t:k))) ≠ 0 := by
  classical
  let c := y 0 + y 1*a 0 + y 2*a 1 + y 3*a 2
  let P : Polynomial k := Polynomial.C c + Polynomial.C (y 1)*Polynomial.X +
    Polynomial.C (y 2)*Polynomial.X^2 + Polynomial.C (y 3)*Polynomial.X^3
  have value (z : k) : P.eval z = dot y (conicCentre (twistedCentreTail a z)) := by
    simp [P,c,dot,Fin.sum_univ_succ,conicCentre,twistedCentreTail]
    ring
  have nonzero : P ≠ 0 := by
    intro h
    have cf (j : ℕ) := congrArg (fun p : Polynomial k ↦ p.coeff j) h
    have h₁ : y 1 = 0 := by simpa [P,Polynomial.coeff_C_mul,Polynomial.coeff_X,Polynomial.coeff_X_pow] using cf 1
    have h₂ : y 2 = 0 := by simpa [P,Polynomial.coeff_C_mul,Polynomial.coeff_X,Polynomial.coeff_X_pow] using cf 2
    have h₃ : y 3 = 0 := by simpa [P,Polynomial.coeff_C_mul,Polynomial.coeff_X,Polynomial.coeff_X_pow] using cf 3
    have h₀ : y 0 = 0 := by simpa [P,c,h₁,h₂,h₃] using cf 0
    exact ny (funext fun i ↦ by fin_cases i <;> assumption)
  have degree : P.natDegree ≤ 3 := by
    apply Polynomial.natDegree_add_le_of_degree_le
    · apply Polynomial.natDegree_add_le_of_degree_le
      · apply Polynomial.natDegree_add_le_of_degree_le (by simp)
        exact (Polynomial.natDegree_C_mul_le ..).trans (by simp)
      · exact (Polynomial.natDegree_C_mul_le ..).trans (by simp)
    · exact (Polynomial.natDegree_C_mul_le ..).trans (by simp)
  obtain ⟨bad,bound,good⟩ := polynomialExceptionalNodes P nonzero T
  exact ⟨bad,bound.trans degree,fun t ht outside zero ↦ good t ht outside ((value _).trans zero)⟩

private def integerCentre {b : ℕ} (u : Fin 3 → Fin (b+1)) (t : ℤ) : Vec ℤ 3 :=
  twistedCentreTail (fun i ↦ ((u i).val:ℤ)) t

private theorem integerCentre_cast {k : Type} [Field k] {b : ℕ} (u : Fin 3 → Fin (b+1)) (t : ℤ) :
    (fun i ↦ (integerCentre u t i : k)) = twistedCentreTail (fun i ↦ ((u i).val:k)) (t:k) := by
  funext i; simp [integerCentre,twistedCentreTail]

/-- Bounded projections preserving conic coefficient height over every fixed number field. The
list of matrices and the height constant are chosen before the conic, its plane and its Chow form. -/
theorem conicProjections : Claim.conicProjections := by
  classical
  intro K _ _ ξ pos less
  let η := 1-ξ
  have nonneg : 0 ≤ η := sub_nonneg.mpr less.le
  let e := Fintype.equivFin ConicDirections
  let m := Fintype.card ConicDirections
  have : NeZero m := ⟨Fintype.card_ne_zero⟩
  obtain ⟨T,V,hV,specialize⟩ := polynomialTuple_specialization K m 6 3 ξ pos
  obtain ⟨b,avoid⟩ := twistedChowTests_noCommonRoot
  let tail (u : Fin 3 → Fin (b+1)) (i : Fin 3) := ((u i).val:K)
  choose c hc recover using fun u ↦ twistedChowTests_recover_height K (tail u)
  let R := 1 + ∑ u, c u
  have leR (u) : c u ≤ R :=
    (Finset.single_le_sum (fun v _ ↦ zero_le_one.trans (hc v)) (Finset.mem_univ u)).trans (le_add_of_nonneg_left zero_le_one)
  have posR : 0 < R := zero_lt_one.trans_le (le_add_of_nonneg_right (Finset.sum_nonneg fun u _ ↦ zero_le_one.trans (hc u)))
  obtain ⟨W,hW,testBound⟩ := fixedPolynomialTests_height (quadraticGridPoint (k := K) (m := 3)) 2
  let C := R^η*V*W
  have posC : 0 < C := mul_pos (mul_pos (Real.rpow_pos_of_pos posR _) (zero_lt_one.trans_le hV)) (zero_lt_one.trans_le hW)
  let maps := (Finset.univ ×ˢ T).image (fun p ↦ conicCentreMatrix (integerCentre (b := b) p.1 p.2))
  refine ⟨maps,C⁻¹,inv_pos.mpr posC,?_⟩
  intro S Ψ smooth chow
  obtain ⟨u,free⟩ := avoid K S Ψ smooth chow
  let g (j : Fin m) := twistedChowTest (tail u) (quadraticGridPoint (e.symm j)) Ψ
  have deg (j) : (g j).natDegree ≤ 6 := twistedChowTest_degree _ _ Ψ chow.1
  have free' (z : Alg K) : ∃ j, (g j).eval₂ (algebraMap K (Alg K)) z ≠ 0 := by
    obtain ⟨w,hw⟩ := free z
    exact ⟨e w,by simpa only [g,Equiv.symm_apply_apply,tail] using hw⟩
  obtain ⟨y,Q,ny,hom,locus,regular⟩ := smooth
  let ι := algebraMap K (Alg K)
  have ny' : ι ∘ y ≠ 0 := fun eq ↦ ny (funext fun i ↦ ι.injective ((congrFun eq i).trans ι.map_zero.symm))
  obtain ⟨bad,size,out⟩ := twistedCentre_plane_exceptions (ι ∘ y) ny' (fun i ↦ ((u i).val : Alg K)) T
  obtain ⟨t,ht,good,high⟩ := specialize g deg free' bad size
  let z := integerCentre u t
  let q := conicChowSlice (fun i ↦ (z i:K)) Ψ
  have outside : dot (ι ∘ y) (conicCentre (fun i ↦ (z i:Alg K))) ≠ 0 := by
    rw [show z = integerCentre u t from rfl,integerCentre_cast]
    exact out t ht good
  obtain ⟨geo,inj,img⟩ := conicChowSlice_geometry S y Q ny hom locus regular Ψ chow z outside
  refine ⟨conicCentreMatrix z,Finset.mem_image.mpr ⟨⟨u,t⟩,Finset.mem_product.mpr ⟨Finset.mem_univ _,ht⟩,rfl⟩,
    q,geo,inj,img,?_⟩
  let H := Height.mulHeight (polynomialArray g 6)
  have array : H = Height.mulHeight
      (polynomialArray (fun w : ConicDirections ↦ twistedChowTest (tail u) (quadraticGridPoint w) Ψ) 6) :=
    Height.mulHeight_comp_equiv (e.symm.prodCongr (Equiv.refl (Fin 7)))
      (polynomialArray (fun w : ConicDirections ↦ twistedChowTest (tail u) (quadraticGridPoint w) Ψ) 6)
  have input : coeffHeight Ψ ≤ R*H := (recover u Ψ chow.1 chow.2.2.1).trans (by rw [← array]; gcongr; exact leR u)
  have value (j) : (g j).eval (t:K) = eval (quadraticGridPoint (e.symm j)) q := by
    change (g j).eval₂ (RingHom.id K) (t:K) = _
    dsimp only [g]
    rw [twistedChowTest_eval]
    simp [q,z,integerCentre_cast,tail,MvPolynomial.map_id]
  have heightValue : Height.mulHeight (fun j ↦ (g j).eval (t:K)) ≤ W * coeffHeight q := by
    rw [funext value]
    exact (Height.mulHeight_comp_equiv e.symm (fun w ↦ eval (quadraticGridPoint w) q)).le.trans
      (testBound q geo.1.totalDegree_le)
  apply (inv_mul_le_iff₀ posC).mpr
  calc
    (coeffHeight Ψ)^η ≤ (R*H)^η := Real.rpow_le_rpow (Height.mulHeight_pos _).le input nonneg
    _ = R^η*H^η := Real.mul_rpow posR.le (Height.mulHeight_pos _).le
    _ ≤ R^η*(V*(W*coeffHeight q)) := mul_le_mul_of_nonneg_left
      (high.trans (mul_le_mul_of_nonneg_left heightValue (zero_le_one.trans hV))) (Real.rpow_pos_of_pos posR _).le
    _ = C*coeffHeight q := by dsimp only [C]; ring

end DimensionGrowth
